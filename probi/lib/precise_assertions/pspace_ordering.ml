(* Functions to check if a probability space is an extension of another *)

open Prob_space_t
open Atoms_utils
open Smtencoding
open Base

(* TODO this is currently mega broken, add independency checks *)

(*
  The definition is (F1, 𝜇1) <= (F2, 𝜇2) iff F1 ⊆ C(F2) ∧ 𝜇1 = 𝜇2|F1

  Since we use atom-based representation, we have to rephrase them.
  (1)  F1 ⊆ C(F2)      becomes (Lemma 1.6):
      ∀ a2 ∈ C(F2), ∃! a1 ∈ F1 . a2 ⊆ a1
  (2)  𝜇1 = 𝜇2|F1   becomes:
      ∀ a1 ∈ F1, 𝜇1(a1) = sum_{a2 | a2 ⊆ a1} 𝜇2(a2)

  We observe that, since atoms are disjoint, the uniqueness of a1 in condition
      ∀ a2 ∈ F2, ∃! a1 ∈ F1 . a2 ⊆ a1
  is redundant.

  Since a2 ∈ C(F2), the condition is vacuously true on any a2 ∈ F2 such that
  𝜇2(a2) = 0 because we just split it down to singletons. Moreover, a2 ∈ C(F2)
  iff a2 ∈ F2 if 𝜇2(a2) > 0, so we can only consider atoms with prob > 0 in F2
*)

(** Returns a map from atoms of P2 to atoms of P1 corresponding to inclusion,
    ignoring atoms with prob 0. If any atom of P2 with prob > 0 is not included
    in an atom of P1 with prob > 0, returns None.

    Internally, encodes everything as a single, big SMT query and retrieves the
    association a-posteriori. This allows better handling of non-trivially empty
    atoms. *)
let get_inclusion_map (ctx : Z3.context) (vars : Ir.Types.variables_types)
    (p1 : prob_space) (p2 : prob_space) : (atom, atom) List.Assoc.t option =
  let solver = Z3.Solver.mk_solver ctx None in
  let state_sort = Smtencoding.Program_states.make_state_sort ctx vars in
  let u_state_vars, u_accessors =
    Smtencoding.Program_states.make_split_accessors ctx state_sort
  in
  (* Make the lists Atoms(P1) and Atoms(P2).

     We only keep atoms of p1 with prob > 0. This is sound because all of them
     should be unified in Null anyway. If an atom at2 of p2 should be included
     in an atom at1 of prob 0, then it must have prob 0 itself, so it gets
     mapped to Null anyway. Therefore, if the atom at2 has prob > 0 and would
     be mapped in an atom of prob 0, it doesn't find a match and returns None.
    *)
  let atoms_nonnull (p : prob_space) =
    all_atoms_of p.salg.atoms
    |> List.filter ~f:(fun at ->
        not (Symbolic_probabilities.equal_0_expr_forall ctx vars (p.mu at)))
    |> List.mapi ~f:(fun i at -> (i, at))
  in
  let atoms_p1_nonnull = atoms_nonnull p1 in
  let atoms_p2_nonnull = atoms_nonnull p2 in
  (* For each pair (at1, at2) ∈ Atoms(P1) × Atoms(P2), add a var
     i_{at1, at2} = (st ∈ a2 => st ∈ a1) *)
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let add_indicator_constraint indicator at1 at2 =
    let in_at1 = p1.salg.make_state_in_atom ctx u_accessors at1 in
    let in_at2 = p2.salg.make_state_in_atom ctx u_accessors at2 in
    let at2_implies_at1 =
      Z3.Quantifier.expr_of_quantifier
        (Z3.Quantifier.mk_forall_const ctx u_state_vars
           (Z3.Boolean.mk_implies ctx in_at2 in_at1)
           None [] [] None None)
    in
    Z3.Solver.add solver [ Z3.Boolean.mk_eq ctx indicator at2_implies_at1 ]
  in
  (* Indicators i_{at1,at2} are stored in a two-level associative list. The
      first level is the index of at2, the second the index of at1. *)
  let indicators : (int, (int, Z3.Expr.expr) List.Assoc.t) List.Assoc.t =
    List.map atoms_p2_nonnull ~f:(fun (i2, at2) ->
        ( i2,
          List.map atoms_p1_nonnull ~f:(fun (i1, at1) ->
              let iname = Printf.sprintf "_i_%d_%d" i1 i2 in
              let i12 = Z3.Expr.mk_const_s ctx iname bool_sort in
              add_indicator_constraint i12 at1 at2;
              (i1, i12)) ))
  in
  (* For each at2 ∈ Atoms(P2) add a constraint that at least one of the
     i_{.,at2} is true *)
  List.map indicators ~f:(fun (_i2, inds) ->
      inds |> List.map ~f:snd |> Z3.Boolean.mk_or ctx)
  |> Z3.Solver.add solver;
  (* SMT solve *)
  match Z3.Solver.check solver [] with
  | Z3.Solver.UNSATISFIABLE -> None
  | Z3.Solver.UNKNOWN -> failwith "Too hard for the SMT"
  | Z3.Solver.SATISFIABLE ->
      let model = Option.value_exn (Z3.Solver.get_model solver) in
      let get_containing_atom
          ((i2, inds) : int * (int, Z3.Expr.expr) Base.List.Assoc.t) :
          (atom * atom) option =
        let at2 = List.nth_exn atoms_p2_nonnull i2 |> snd in
        (* Inspect the model, looking for an i_{.,at2} that is true *)
        let indicators_true =
          List.filter inds ~f:(fun (_, ind) ->
              Z3.Model.get_const_interp_e model ind
              |> Option.filter ~f:(Z3.Expr.equal (Z3.Boolean.mk_true ctx))
              |> Option.is_some)
        in
        if List.length indicators_true > 1 then
          failwith
            ("Multiple associations for a single atom" ^ Int.to_string i2 ^ "\n"
           ^ Z3.Model.to_string model)
        else
          (* This was SAT, so there is at least one *)
          List.hd_exn indicators_true
          |> fst
          |> List.nth_exn atoms_p1_nonnull
          |> snd
          |> fun at1 -> Some (at2, at1)
      in
      indicators |> List.map ~f:get_containing_atom |> Option.all

(* <= between probability spaces: checks p1 <= p2 *)
let le (ctx : Z3.context) (vars : Ir.Types.variables_types) (p1 : prob_space)
    (p2 : prob_space) : bool =
  (* If p1 <= p2 then there is a map from atoms of p2 to atoms of p1 *)
  match get_inclusion_map ctx vars p1 p2 with
  | None -> false
  | Some map_2_to_1 ->
      (* For every atom in p1, we compute the sum of probabilities of atoms in
         p2 mapped to it *)
      let combined_probs : (atom, Z3.Expr.expr) Hashtbl.t =
        Hashtbl.group ~growth_allowed:false ~size:(List.length map_2_to_1)
          (module AtomHelpers)
          map_2_to_1
          ~get_key:(fun (_at2, at1) -> at1)
          ~get_data:(fun (at2, _at1) -> p2.mu at2)
          ~combine:(fun ats1 ats2 -> Z3.Arithmetic.mk_add ctx [ ats1; ats2 ])
      in
      (* Checks (2) *)
      Hashtbl.to_alist combined_probs
      |> List.for_all ~f:(fun (at1, prob) ->
          if equal_atom at1 AtNull then true
          else
            let muat1 = p1.mu at1 in
            Symbolic_probabilities.equal_expr_forall ctx vars muat1 prob)
