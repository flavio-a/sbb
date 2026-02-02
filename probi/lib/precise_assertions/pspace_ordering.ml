(* Functions to check if a probability space is an extension of another *)

open Prob_space_t
open Atoms_utils
open Smtencoding
open Base
open Option.Let_syntax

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

(* Indicators i_{at1,at2} are stored in a two-level associative list. The
   first level is the index of at2, the second the index of at1. *)
type indicators_set = (int, (int, Z3.Expr.expr) List.Assoc.t) List.Assoc.t

(** Returns an expression encoding the existence of an inclusion map between P2
    and P1, namely that every atom of P2 of non-null probability is included in
    an atom of P1 of non-null probability.

    The association is stored in logical variables, whose list is returned
    together with the expression encoding the inclusion map. *)
let mk_smt_inclusion_map (ctx : Z3.context)
    (accessors : Program_states.accessors_association)
    (u_state_vars : Z3.Expr.expr list) (p1 : prob_space) (p2 : prob_space) :
    Z3.Expr.expr * indicators_set =
  (* Make the lists Atoms(P1) and Atoms(P2). *)
  let atoms_p1 = all_atoms_of p1.salg.atoms in
  let atoms_p2 = all_atoms_of p2.salg.atoms in
  (* Giving names to probabilities of atoms *)
  let real_sort = Z3.Arithmetic.Real.mk_sort ctx in
  let z3_0f = Symbolic_probabilities.z3_0f ctx in
  let p1_atoms_prob_exprs, p1_atoms_prob =
    List.fold_mapi atoms_p1 ~init:[] ~f:(fun i prob_exprs at1 ->
        let muname = Printf.sprintf "_mu_1_%d" i in
        let mu1i = Z3.Expr.mk_const_s ctx muname real_sort in
        let mu1i_def = Z3.Boolean.mk_eq ctx mu1i (p1.mu at1) in
        let mu1i_in01 = Symbolic_probabilities.z3_between_0_1 ctx mu1i in
        (mu1i_def :: mu1i_in01 :: prob_exprs, (i, at1, mu1i)))
  in
  let p2_atoms_prob_exprs, p2_atoms_prob =
    List.fold_mapi atoms_p2 ~init:[] ~f:(fun i prob_exprs at2 ->
        let muname = Printf.sprintf "_mu_2_%d" i in
        let mu2i = Z3.Expr.mk_const_s ctx muname real_sort in
        let mu2i_def = Z3.Boolean.mk_eq ctx mu2i (p2.mu at2) in
        let mu2i_in01 = Symbolic_probabilities.z3_between_0_1 ctx mu2i in
        (mu2i_def :: mu2i_in01 :: prob_exprs, (i, at2, mu2i)))
  in
  let atoms_prob_expr =
    Z3.Boolean.mk_and ctx (p1_atoms_prob_exprs @ p2_atoms_prob_exprs)
  in
  (* For each pair (at1, at2) ∈ Atoms(P1) × Atoms(P2), add a var
     i_{at1, at2} = ite (mu_at1 > 0 /\ mu_at2 > 0) (forall st . st ∈ a2 => st ∈ a1) false *)
  let make_indicator_def indicator (_i1, at1, mu1at) (_i2, at2, mu2at) =
    let mu1at_notnull = Z3.Boolean.mk_distinct ctx [ z3_0f; mu1at ] in
    let mu2at_notnull = Z3.Boolean.mk_distinct ctx [ z3_0f; mu2at ] in
    let ite_guard = Z3.Boolean.mk_and ctx [ mu1at_notnull; mu2at_notnull ] in
    let in_at1 = p1.salg.make_state_in_atom ctx accessors at1 in
    let in_at2 = p2.salg.make_state_in_atom ctx accessors at2 in
    let at2_implies_at1 =
      Z3.Quantifier.expr_of_quantifier
        (Z3.Quantifier.mk_forall_const ctx u_state_vars
           (Z3.Boolean.mk_implies ctx in_at2 in_at1)
           None [] [] None None)
    in
    Z3.Boolean.mk_eq ctx indicator
      (Z3.Boolean.mk_ite ctx ite_guard at2_implies_at1 (Z3.Boolean.mk_false ctx))
  in
  (* Indicators i_{at1,at2} are stored in a two-level associative list. The
      first level is the index of at2, the second the index of at1. *)
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let indicator_defs, (indicators : indicators_set) =
    List.fold_map p2_atoms_prob ~init:[] ~f:(fun old_defs at2' ->
        let i2, _, _ = at2' in
        let new_defs, indicators =
          List.fold_map p1_atoms_prob ~init:old_defs ~f:(fun old_defs at1' ->
              let i1, _, _ = at1' in
              let iname = Printf.sprintf "_i_%d_%d" i1 i2 in
              let i12 = Z3.Expr.mk_const_s ctx iname bool_sort in
              let indicator_def = make_indicator_def i12 at1' at2' in
              (indicator_def :: old_defs, (i1, i12)))
        in
        (new_defs, (i2, indicators)))
  in
  let indicators_expr = Z3.Boolean.mk_and ctx indicator_defs in
  (* For each at2 ∈ Atoms(P2) add a constraint that at least one of the
     i_{.,at2} is true *)
  let prob_null_or_one_inclusion (i2, inds_at2) : Z3.Expr.expr =
    let inds_at2 = List.map ~f:snd inds_at2 in
    let _, _, mu2at = List.nth_exn p2_atoms_prob i2 in
    let mu2at_null = Z3.Boolean.mk_eq ctx z3_0f mu2at in
    Z3.Boolean.mk_or ctx [ mu2at_null; Utils.mk_exactly_one ctx inds_at2 ]
  in
  let at_least_one_expr : Z3.Expr.expr =
    List.map indicators ~f:prob_null_or_one_inclusion |> Z3.Boolean.mk_and ctx
  in
  ( Z3.Boolean.mk_and ctx [ atoms_prob_expr; indicators_expr; at_least_one_expr ],
    indicators )

(** Returns a map from atoms of P2 to atoms of P1 corresponding to inclusion,
    ignoring atoms with prob 0. If any atom of P2 with prob > 0 is not included
    in an atom of P1 with prob > 0, returns None.

    Internally, encodes everything as a single, big SMT query and retrieves the
    association a-posteriori. This allows better handling of non-trivially empty
    atoms. *)
let get_inclusion_map (ctx : Z3.context) (vars : Ir.Types.variables_types)
    (p1 : prob_space) (p2 : prob_space) :
    (atom, atom option) List.Assoc.t option =
  let solver = Z3.Solver.mk_solver ctx None in
  let accessors, u_state_vars =
    Smtencoding.Program_states.make_vars_accessors ctx vars
  in
  let constrs, indicators =
    mk_smt_inclusion_map ctx accessors u_state_vars p1 p2
  in
  Z3.Solver.add solver [ constrs ];
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  (* SMT solve *)
  match Z3.Solver.check solver [] with
  | Z3.Solver.UNSATISFIABLE -> None
  | Z3.Solver.UNKNOWN -> failwith "Too hard for the SMT"
  | Z3.Solver.SATISFIABLE ->
      let model = Option.value_exn (Z3.Solver.get_model solver) in
      (* Make the lists Atoms(P1) and Atoms(P2). *)
      let atoms_p1 = all_atoms_of p1.salg.atoms in
      let atoms_p2 = all_atoms_of p2.salg.atoms in
      let get_containing_atom
          ((i2, inds) : int * (int, Z3.Expr.expr) Base.List.Assoc.t) :
          atom * atom option =
        let at2 = List.nth_exn atoms_p2 i2 in
        (* Inspect the model, looking for an i_{.,at2} that is true *)
        let indicators_true =
          List.filter inds ~f:(fun (_, ind) ->
              Z3.Model.get_const_interp_e model ind
              |> Option.filter ~f:(Z3.Expr.equal (Z3.Boolean.mk_true ctx))
              |> Option.is_some)
        in
        (* This was SAT, so either there is one containing atom or the
           probability is 0 *)
        List.hd indicators_true >>| fst >>| List.nth_exn atoms_p1 |> fun at1 ->
        (at2, at1)
      in
      indicators |> List.map ~f:get_containing_atom |> return

(** Makes an expression encoding that, for each atom at1 of p1, the sum of
    probabilities of atoms of p2 included in at1 is equal to the probability of
    at1. *)
(* let mk_probabilities_match (ctx : Z3.context)
    (accessors : Program_states.accessors_association)
    (u_state_vars : Z3.Expr.expr list) (p1 : prob_space) (p2 : prob_space)
    (indicators : indicators_set) : Z3.Expr.expr =
  let atoms_p1 = all_atoms_of p1.salg.atoms in

  let combined_probs : (int, Z3.Expr.expr) Hashtbl.t =
    Hashtbl.group ~growth_allowed:false ~size:(List.length map_2_to_1)
      (module Int)
      map_2_to_1
      ~get_key:(fun (_at2, at1) -> at1 |> Option.value_exn)
      ~get_data:(fun (at2, _at1) -> p2.mu at2)
      ~combine:(fun ats1 ats2 -> Z3.Arithmetic.mk_add ctx [ ats1; ats2 ])
  in
  (* Checks (2) *)
  Hashtbl.to_alist combined_probs
  |> List.for_all ~f:(fun (at1, prob) ->
      if equal_atom at1 AtNull then true
      else
        let muat1 = p1.mu at1 in
        Symbolic_probabilities.equal_expr_forall ctx vars muat1 prob) *)

(* TODO this is currently mega broken, add independency checks *)

(* <= between probability spaces: checks p1 <= p2 *)
let le (ctx : Z3.context) (vars : Ir.Types.variables_types) (p1 : prob_space)
    (p2 : prob_space) : bool =
  (* let accessors, u_state_vars =
    Smtencoding.Program_states.make_vars_accessors ctx vars
  in *)
  (* let inclusion_map_expr, indicators =
    mk_smt_inclusion_map ctx accessors u_state_vars p1 p2
  in *)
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
          ~get_key:(fun (_at2, at1) -> at1 |> Option.value_exn)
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

(* Stdlib.print_endline (Z3.Solver.to_string solver); *)
