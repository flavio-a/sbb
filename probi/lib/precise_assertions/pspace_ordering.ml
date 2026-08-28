(* Functions to check if a probability space is an extension of another *)

open Atoms
open Prob_space_t
open Smtencoding
open Smtencoding.Smt_utils
open Smtencoding.Encode_program_states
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

type indicators_set = (int, (int, Smtml.Expr.t) List.Assoc.t) List.Assoc.t
(** Indicators [i_{at1,at2}] are stored in a two-level associative list. The
    first level is the index of at2, the second the index of at1. *)

(* Output of the mk_smt_inclusion_map function *)
type inclusion_map_encoding = {
  encoding : Smtml.Expr.t;
  indicators : indicators_set;
  mu1_values : Smtml.Expr.t list;
  mu2_values : Smtml.Expr.t list;
}

(** Makes an expression that defines the indicator [i_{at1,at2}], namely:

    [ite (mu_at1 > 0 ∧ mu_at2 > 0) (∀ st . st ∈ a2 => st ∈ a1) false]

    This expression is true iff [at2 ⊆ at1]. *)
let make_indicator_def (accessors : accessors_association)
    (state_vars : Smtml.Expr.t list) (p1 : prob_space) (p2 : prob_space)
    (at1 : atom) (at2 : atom) : Smtml.Expr.t =
  let mu1at_notnull = mk_nonnull (p1.mu at1) in
  let mu2at_notnull = mk_nonnull (p2.mu at2) in
  let ite_guard = Smtml.Expr.Bool.and_ mu1at_notnull mu2at_notnull in
  let in_at1 = p1.mk_state_in_atom accessors at1 in
  let in_at2 = p2.mk_state_in_atom accessors at2 in
  let at2_implies_at1 =
    Quantifiers_utils.mk_forall_expr state_vars
      (Smtml.Expr.Bool.implies in_at2 in_at1)
  in
  Smtml.Expr.Bool.ite ite_guard at2_implies_at1 Smtml.Expr.Bool.false_

(** Returns an expression encoding the existence of an inclusion map between P2
    and P1, namely that every atom of P2 of non-null probability is included in
    an atom of P1 of non-null probability.

    Return an expression encoding the inclusion map, a list of indicators
    (expressions that are true iff atom at2 is included in atom at1) and a list
    of probabilities of each atom (as expressions). *)
let mk_smt_inclusion_map (accessors : accessors_association)
    (state_vars : Smtml.Expr.t list) (p1 : prob_space) (p2 : prob_space) :
    inclusion_map_encoding =
  let p1_atoms = all_atoms_of p1.atoms in
  let p2_atoms = all_atoms_of p2.atoms in
  let mu1_values = List.map p1_atoms ~f:p1.mu in
  let mu2_values = List.map p2_atoms ~f:p2.mu in
  (* For each pair (at1, at2) ∈ Atoms(P1) × Atoms(P2), creates an expression
     that indicates whether at2 ⊆ at1. *)
  let make_indicator_def = make_indicator_def accessors state_vars p1 p2 in
  (* Indicators i_{at1,at2} are stored in a two-level associative list. The
      first level is the index of at2, the second the index of at1. *)
  let indicators =
    List.mapi p2_atoms ~f:(fun i2 at2 ->
        let indicators =
          List.mapi p1_atoms ~f:(fun i1 at1 ->
              let i12 = make_indicator_def at1 at2 in
              (i1, i12))
        in
        (i2, (indicators, p2.mu at2)))
  in
  (* For each at2 ∈ Atoms(P2) add a constraint that either at2 has null
     probability or exactly one of the i_{.,at2} is true. *)
  let prob_null_or_one_ind (_, (inds_at2, mu2at)) : Smtml.Expr.t =
    let inds_at2 = List.map ~f:snd inds_at2 in
    let mu2at_null = mk_null mu2at in
    Smtml.Expr.Bool.or_ mu2at_null (mk_exactly_one inds_at2)
  in
  {
    encoding = List.map indicators ~f:prob_null_or_one_ind |> mk_and_all;
    indicators = List.Assoc.map indicators ~f:fst;
    mu1_values;
    mu2_values;
  }

(** Makes an expression encoding that, for each atom at1 of p1, the sum of
    probabilities of atoms of p2 included in at1 is equal to the probability of
    at1. *)
let mk_probabilities_match (inclusion_map : inclusion_map_encoding) :
    Smtml.Expr.t =
  (* Transpose the indicators so that they are grouped by at1 instead of at2 *)
  let indicators_by_at1 =
    List.map inclusion_map.indicators ~f:(fun (_, l) -> List.map l ~f:snd)
    |> List.transpose_exn
  in
  let mu2ite (i2 : int) (ind : Smtml.Expr.t) : Smtml.Expr.t =
    Smtml.Expr.Bool.ite ind (List.nth_exn inclusion_map.mu2_values i2) smt_0f
  in
  let mk_sum_all (es : Smtml.Expr.t list) : Smtml.Expr.t =
    match es with
    | [] -> smt_0f
    | e :: rest ->
        List.fold rest ~init:e ~f:(fun acc e ->
            Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Add acc e)
  in
  let combined_probs : Smtml.Expr.t List.t =
    List.mapi indicators_by_at1 ~f:(fun i1 inds ->
        let mu1at = List.nth_exn inclusion_map.mu1_values i1 in
        let mu2sum = List.mapi inds ~f:mu2ite |> mk_sum_all in
        Smtml.Expr.Bool.equal mu1at mu2sum)
  in
  mk_and_all combined_probs

(** Makes the big expression for [P1 <= P2], namely
    [hasModel(P2)) ⇒(hasModel(P1) ∧ inclusion_map ∧ probabilities match)], that
    can be wrapped in quantifications. *)
let mk_le_inner (accessors : accessors_association)
    (state_vars : Smtml.Expr.t list) (p1 : prob_space) (p2 : prob_space) :
    Smtml.Expr.t =
  let has_model_p1 = p1.has_model_constraint accessors in
  let has_model_p2 = p2.has_model_constraint accessors in
  let inclusion_map = mk_smt_inclusion_map accessors state_vars p1 p2 in
  let probabilities_match = mk_probabilities_match inclusion_map in
  let model_p1_inclusion_prob =
    mk_and_all [ has_model_p1; inclusion_map.encoding; probabilities_match ]
  in
  let le_expr = Smtml.Expr.Bool.implies has_model_p2 model_p1_inclusion_prob in
  le_expr |> smt_simplify_bexpr_expr

(** Makes the expression for [¬(P1 <= P2)], namely
    [hasModel(P2)) ∧ ¬(hasModel(P1) ∧ inclusion_map ∧ probabilities match)],
    conjoined with universal constraints (eg. sum of prob = 1). *)
let mk_not_le_inner (vars : Ir.Types.variables_environment)
    (accessors : accessors_association) (state_vars : Smtml.Expr.t list)
    (p1 : prob_space) (p2 : prob_space) : Smtml.Expr.t =
  let has_model_p1 = p1.has_model_constraint accessors in
  let has_model_p2 = p2.has_model_constraint accessors in
  let inclusion_map = mk_smt_inclusion_map accessors state_vars p1 p2 in
  let probabilities_match = mk_probabilities_match inclusion_map in
  let model_p1_inclusion_prob =
    mk_and_all [ has_model_p1; inclusion_map.encoding; probabilities_match ]
    |> Smtml.Expr.Bool.not
  in
  let constraints =
    List.filter_map vars ~f:(fun (v, tau) ->
        match tau with
        | { var_type = TDistribution var_type; qualifier = VarUniversal } ->
            Some
              (Quantifiers_utils.universal_distribution_to_vars v var_type
              |> snd)
        | { var_type = TBasic _; qualifier = VarUniversal } -> None
        | { var_type = _; qualifier = _ } -> None)
  in
  let le_expr =
    mk_and_all ([ has_model_p2; model_p1_inclusion_prob ] @ constraints)
  in
  le_expr |> smt_simplify_bexpr_expr

(** <= between probability spaces: checks [p1 <= p2].

    It actually checks if [¬(p1 <= p2)] is UNSAT, so UNSAT means that
    [p1 <= p2]. *)
let le (solver : Z3Batch.t) (vars : Ir.Types.variables_environment)
    (p1 : prob_space) (p2 : prob_space) : [ `Sat | `Unsat | `Unknown ] =
  (* Stdlib.print_endline "######## Starting encoding..."; *)
  let accessors, st_vars = make_vars_accessors ~prefix:"IRRELEVANT" vars in
  (* encode `P1 <= P2` as (UNSAT of)
     ∃ u_vars . hasModel(P2) ∧ ¬(hasModel(P1) ∧ inclusion_map ∧ probabilities match)
    *)
  let le_expr = mk_not_le_inner vars accessors st_vars p1 p2 in
  (* Stdlib.print_endline "######## Sending to SMT solver..."; *)
  Z3Batch.add solver [ le_expr ];
  (* Stdlib.print_endline (Smtml.Expr.to_string le_expr); *)
  Z3Batch.check solver []
