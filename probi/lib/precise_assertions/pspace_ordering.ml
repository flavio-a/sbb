(* Functions to check if a probability space is an extension of another *)

open Prob_space_t
open Atoms_utils
open Smtencoding
open Base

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

    The association is stored in logical variables. Return the expression
    encoding the inclusion map, together with a list of the indicator variables
    and a list of symbols corresponding to the probabilities of each atom. *)
let mk_smt_inclusion_map (ctx : Z3.context)
    (accessors : Program_states.accessors_association)
    (u_state_vars : Z3.Expr.expr list) (p1 : prob_space) (p2 : prob_space) :
    Z3.Expr.expr * indicators_set * Z3.Symbol.symbol list =
  (* Make the lists Atoms(P1) and Atoms(P2). *)
  let atoms_p1 = all_atoms_of p1.salg.atoms in
  let atoms_p2 = all_atoms_of p2.salg.atoms in
  (* Giving names to probabilities of atoms *)
  let real_sort = Z3.Arithmetic.Real.mk_sort ctx in
  let z3_0f = Symbolic_probabilities.z3_0f ctx in
  let p1_atoms_prob_exprs, p1_atoms_prob =
    List.fold_mapi atoms_p1 ~init:[] ~f:(fun i prob_exprs at1 ->
        let mu1i_s = Z3.Symbol.mk_string ctx (Printf.sprintf "_mu_1_%d" i) in
        let mu1i = Z3.Expr.mk_const ctx mu1i_s real_sort in
        let mu1i_def = Z3.Boolean.mk_eq ctx mu1i (p1.mu at1) in
        let mu1i_in01 = Symbolic_probabilities.z3_between_0_1 ctx mu1i in
        (mu1i_def :: mu1i_in01 :: prob_exprs, (i, at1, mu1i, mu1i_s)))
  in
  let p2_atoms_prob_exprs, p2_atoms_prob =
    List.fold_mapi atoms_p2 ~init:[] ~f:(fun i prob_exprs at2 ->
        let mu2i_s = Z3.Symbol.mk_string ctx (Printf.sprintf "_mu_2_%d" i) in
        let mu2i = Z3.Expr.mk_const ctx mu2i_s real_sort in
        let mu2i_def = Z3.Boolean.mk_eq ctx mu2i (p2.mu at2) in
        let mu2i_in01 = Symbolic_probabilities.z3_between_0_1 ctx mu2i in
        (mu2i_def :: mu2i_in01 :: prob_exprs, (i, at2, mu2i, mu2i_s)))
  in
  let fourth (_, _, _, x) = x in
  let mu_symbols_list = p1_atoms_prob @ p2_atoms_prob |> List.map ~f:fourth in
  let atoms_prob_expr =
    Z3.Boolean.mk_and ctx (p1_atoms_prob_exprs @ p2_atoms_prob_exprs)
  in
  (* For each pair (at1, at2) ∈ Atoms(P1) × Atoms(P2), add a var
     i_{at1, at2} = ite (mu_at1 > 0 /\ mu_at2 > 0) (forall st . st ∈ a2 => st ∈ a1) false *)
  let make_indicator_def indicator (_i1, at1, mu1at, _) (_i2, at2, mu2at, _) =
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
        let i2, _, _, _ = at2' in
        let new_defs, indicators =
          List.fold_map p1_atoms_prob ~init:old_defs ~f:(fun old_defs at1' ->
              let i1, _, _, _ = at1' in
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
    let _, _, mu2at, _ = List.nth_exn p2_atoms_prob i2 in
    let mu2at_null = Z3.Boolean.mk_eq ctx z3_0f mu2at in
    Z3.Boolean.mk_or ctx [ mu2at_null; Utils.mk_exactly_one ctx inds_at2 ]
  in
  let at_least_one_expr : Z3.Expr.expr =
    List.map indicators ~f:prob_null_or_one_inclusion |> Z3.Boolean.mk_and ctx
  in
  ( Z3.Boolean.mk_and ctx [ atoms_prob_expr; indicators_expr; at_least_one_expr ],
    indicators,
    mu_symbols_list )

(** Returns a map from atoms of P2 to atoms of P1 corresponding to inclusion,
    ignoring atoms with prob 0. If any atom of P2 with prob > 0 is not included
    in an atom of P1 with prob > 0, returns None.

    Internally, encodes everything as a single, big SMT query and retrieves the
    association a-posteriori. This allows better handling of non-trivially empty
    atoms. *)
let get_inclusion_map (ctx : Z3.context) (vars : Ir.Expr.variables_types)
    (p1 : prob_space) (p2 : prob_space) :
    (atom, atom option) List.Assoc.t option =
  let solver = Z3.Solver.mk_solver ctx None in
  let accessors, u_state_vars =
    Smtencoding.Program_states.make_vars_accessors ctx vars
  in
  let constrs, indicators, _mu_symbols =
    mk_smt_inclusion_map ctx accessors u_state_vars p1 p2
  in
  Z3.Solver.add solver [ constrs ];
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
        List.hd indicators_true |> Option.map ~f:fst
        |> Option.map ~f:(List.nth_exn atoms_p1)
        |> fun at1 -> (at2, at1)
      in
      indicators |> List.map ~f:get_containing_atom |> fun at -> Some at

(** Makes an expression encoding that, for each atom at1 of p1, the sum of
    probabilities of atoms of p2 included in at1 is equal to the probability of
    at1. *)
let mk_probabilities_match (ctx : Z3.context) (p1 : prob_space)
    (p2 : prob_space) (indicators : indicators_set) : Z3.Expr.expr =
  (* Transpose the indicators so that they are grouped by at1 instead of at2 *)
  let indicators_by_at1 =
    List.map indicators ~f:(fun (_, l) -> List.map l ~f:snd)
    |> List.transpose_exn
    |> List.zip_exn (all_atoms_of p1.salg.atoms)
    |> List.Assoc.map ~f:(fun l -> List.zip_exn (all_atoms_of p2.salg.atoms) l)
  in
  let mu2ite ((at2, ind) : atom * Z3.Expr.expr) : Z3.Expr.expr =
    Z3.Boolean.mk_ite ctx ind (p2.mu at2) (Symbolic_probabilities.z3_0f ctx)
  in
  let combined_probs : Z3.Expr.expr List.t =
    List.map indicators_by_at1 ~f:(fun (at1, inds) ->
        let mu1at = p1.mu at1 in
        let mu2sum = Z3.Arithmetic.mk_add ctx (List.map inds ~f:mu2ite) in
        Z3.Boolean.mk_eq ctx mu1at mu2sum)
  in
  Z3.Boolean.mk_and ctx combined_probs

(* TODO this is currently mega broken, add independency checks *)

(** <= between probability spaces: checks p1 <= p2 *)
let le (ctx : Z3.context) (vars : Ir.Expr.variables_types) (p1 : prob_space)
    (p2 : prob_space) : bool =
  let accessors, u_state_vars =
    Smtencoding.Program_states.make_vars_accessors ctx vars
  in
  let indep_p1 : Z3.Expr.expr = p1.independecy_constraint in
  let indep_p2 : Z3.Expr.expr = p2.independecy_constraint in
  let (inclusion_map_expr : Z3.Expr.expr), indicators, mu_symbols =
    mk_smt_inclusion_map ctx accessors u_state_vars p1 p2
  in
  (* List of all the indicators and mu variables to existentially quantify after
     forall p *)
  let real_sort = Z3.Arithmetic.Real.mk_sort ctx in
  let inds_mus_list =
    indicators |> List.concat_map ~f:snd |> List.map ~f:snd
    |> List.append
         (List.map mu_symbols ~f:(fun s -> Z3.Expr.mk_const ctx s real_sort))
  in
  let wrap_in_existential_inds_mus expr =
    Z3.Quantifier.expr_of_quantifier
      (Z3.Quantifier.mk_exists_const ctx inds_mus_list expr None [] [] None None)
  in
  let (probabilities_match_expr : Z3.Expr.expr) =
    mk_probabilities_match ctx p1 p2 indicators
  in
  let not_indep_p1_p2 =
    [ indep_p1; indep_p2 ]
    |> List.map ~f:(Z3.Boolean.mk_not ctx)
    |> Z3.Boolean.mk_and ctx
  in
  let indep_p1_p2_inclusion_prob =
    Z3.Boolean.mk_and ctx
      [ indep_p1; indep_p2; inclusion_map_expr; probabilities_match_expr ]
  in
  (* encode `P1 <= P2` as
        forall u_vars .
             (not indep(P1) /\ not indep(P2))
          \/ (indep(P1) /\ indep(P2) /\ inclusion_map /\ probabilities match)
    *)
  let le_expr =
    Z3.Boolean.mk_or ctx [ not_indep_p1_p2; indep_p1_p2_inclusion_prob ]
    |> wrap_in_existential_inds_mus
    |> Program_states.wrap_in_universal_vars ctx vars
  in
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver [ le_expr ];
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  Smtencoding.Utils.is_sat solver []
