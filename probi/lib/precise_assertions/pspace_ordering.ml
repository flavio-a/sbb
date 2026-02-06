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

(* Output of the mk_smt_inclusion_map function *)
type inclusion_map_encoding = {
  encoding : Z3.Expr.expr;
  indicators : indicators_set;
  mu1_values : Z3.Expr.expr list;
  mu2_values : Z3.Expr.expr list;
}

(** Returns an expression encoding the existence of an inclusion map between P2
    and P1, namely that every atom of P2 of non-null probability is included in
    an atom of P1 of non-null probability.

    Return an expression encoding the inclusion map, a list of indicators
    (expressions that are true iff atom at2 is included in atom at1) and a list
    of probabilities of each atom (as expressions). *)
let mk_smt_inclusion_map (ctx : Z3.context)
    (accessors : Encode_expr.accessors_association)
    (state_vars : Z3.Expr.expr list) (p1 : prob_space) (p2 : prob_space) :
    inclusion_map_encoding =
  let z3_0f = Symbolic_probabilities.z3_0f ctx in
  (* Giving "names" to probabilities of atoms *)
  let p1_atoms_prob =
    all_atoms_of p1.atoms |> List.map ~f:(fun at1 -> (at1, p1.mu at1))
  in
  let p2_atoms_prob =
    all_atoms_of p2.atoms |> List.map ~f:(fun at2 -> (at2, p2.mu at2))
  in
  let get_mu = snd in
  let mu1_values = List.map p1_atoms_prob ~f:get_mu in
  let mu2_values = List.map p2_atoms_prob ~f:get_mu in
  (* For each pair (at1, at2) ∈ Atoms(P1) × Atoms(P2), makes the expression
     ite (mu_at1 > 0 /\ mu_at2 > 0) (forall st . st ∈ a2 => st ∈ a1) false.
     This expression is true iff at2 ⊆ at1.
     *)
  let make_indicator_def (at1, mu1at) (at2, mu2at) =
    let mu1at_notnull = Z3.Boolean.mk_distinct ctx [ z3_0f; mu1at ] in
    let mu2at_notnull = Z3.Boolean.mk_distinct ctx [ z3_0f; mu2at ] in
    let ite_guard = Z3.Boolean.mk_and ctx [ mu1at_notnull; mu2at_notnull ] in
    let in_at1 = p1.mk_state_in_atom accessors at1 in
    let in_at2 = p2.mk_state_in_atom accessors at2 in
    let at2_implies_at1 =
      Quantifiers_utils.mk_forall_expr ctx state_vars
        (Z3.Boolean.mk_implies ctx in_at2 in_at1)
    in
    Z3.Boolean.mk_ite ctx ite_guard at2_implies_at1 (Z3.Boolean.mk_false ctx)
  in
  (* Indicators i_{at1,at2} are stored in a two-level associative list. The
      first level is the index of at2, the second the index of at1. *)
  let indicators =
    List.mapi p2_atoms_prob ~f:(fun i2 at2' ->
        let indicators =
          List.mapi p1_atoms_prob ~f:(fun i1 at1' ->
              let i12 = make_indicator_def at1' at2' in
              (i1, i12))
        in
        (i2, (indicators, at2' |> get_mu)))
  in
  (* For each at2 ∈ Atoms(P2) add a constraint that either at2 has null
     probability or exactly one of the i_{.,at2} is true. *)
  let prob_null_or_one_ind (_, (inds_at2, mu2at)) : Z3.Expr.expr =
    let inds_at2 = List.map ~f:snd inds_at2 in
    let mu2at_null = Z3.Boolean.mk_eq ctx z3_0f mu2at in
    Z3.Boolean.mk_or ctx [ mu2at_null; Utils.mk_exactly_one ctx inds_at2 ]
  in
  {
    encoding =
      List.map indicators ~f:prob_null_or_one_ind |> Z3.Boolean.mk_and ctx;
    indicators = List.Assoc.map indicators ~f:fst;
    mu1_values;
    mu2_values;
  }

(** Makes an expression encoding that, for each atom at1 of p1, the sum of
    probabilities of atoms of p2 included in at1 is equal to the probability of
    at1. *)
let mk_probabilities_match (ctx : Z3.context)
    (inclusion_map : inclusion_map_encoding) : Z3.Expr.expr =
  (* Transpose the indicators so that they are grouped by at1 instead of at2 *)
  let indicators_by_at1 =
    List.map inclusion_map.indicators ~f:(fun (_, l) -> List.map l ~f:snd)
    |> List.transpose_exn
    (* |> List.mapi (all_atoms_of p1.salg.atoms)
    |> List.Assoc.map ~f:(fun l -> List.zip_exn (all_atoms_of p2.salg.atoms) l) *)
  in
  let mu2ite (i2 : int) (ind : Z3.Expr.expr) : Z3.Expr.expr =
    Z3.Boolean.mk_ite ctx ind
      (List.nth_exn inclusion_map.mu2_values i2)
      (Symbolic_probabilities.z3_0f ctx)
  in
  let combined_probs : Z3.Expr.expr List.t =
    List.mapi indicators_by_at1 ~f:(fun i1 inds ->
        let mu1at = List.nth_exn inclusion_map.mu1_values i1 in
        let mu2sum = Z3.Arithmetic.mk_add ctx (List.mapi inds ~f:mu2ite) in
        Z3.Boolean.mk_eq ctx mu1at mu2sum)
  in
  Z3.Boolean.mk_and ctx combined_probs

(** <= between probability spaces: checks p1 <= p2 *)
let le (ctx : Z3.context) (vars : Ir.Expr.variables_types) (p1 : prob_space)
    (p2 : prob_space) : bool =
  (* Stdlib.print_endline "Starting encoding..."; *)
  let accessors, st_vars = Program_states.make_vars_accessors ctx vars in
  (* encode `P1 <= P2` as
     forall u_vars .
          (not hasModel(P1) /\ not hasModel(P2))
       \/ (hasModel(P1) /\ hasModel(P2) /\ inclusion_map /\ probabilities match)
    *)
  let has_model_p1 : Z3.Expr.expr = p1.has_model_constraint accessors in
  let has_model_p2 : Z3.Expr.expr = p2.has_model_constraint accessors in
  let inclusion_map = mk_smt_inclusion_map ctx accessors st_vars p1 p2 in
  let (probabilities_match_expr : Z3.Expr.expr) =
    mk_probabilities_match ctx inclusion_map
  in
  let not_indep_p1_p2 =
    [ has_model_p1; has_model_p2 ]
    |> List.map ~f:(Z3.Boolean.mk_not ctx)
    |> Z3.Boolean.mk_and ctx
  in
  let indep_p1_p2_inclusion_prob =
    Z3.Boolean.mk_and ctx
      [
        has_model_p1;
        has_model_p2;
        inclusion_map.encoding;
        probabilities_match_expr;
      ]
  in
  let le_expr =
    Z3.Boolean.mk_or ctx [ not_indep_p1_p2; indep_p1_p2_inclusion_prob ]
    |> Quantifiers_utils.wrap_in_universal_vars ctx vars
  in
  (* Stdlib.print_endline "Sending to SMT solver..."; *)
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver [ le_expr |> Encode_expr.z3_simplify_bexpr_expr ctx ];
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  Smtencoding.Utils.is_sat solver []
