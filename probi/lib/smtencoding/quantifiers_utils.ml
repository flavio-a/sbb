(* Description and utilities of SMT-solver states. *)

open Ir.Types
open Ir.Distribution
open Smt_utils
open Encode_program_states
open Encode_distributions
open Base

(** Wraps an expression in a universal quantification, taking care of empty list
    of variables. *)
let mk_forall_expr (u_vars : Smtml.Expr.t list) (expr : Smtml.Expr.t) :
    Smtml.Expr.t =
  if List.is_empty u_vars then expr else Smtml.Expr.forall u_vars expr

(** Wraps an expression in a existential quantification, taking care of empty
    list of variables. *)
let mk_exists_expr (e_vars : Smtml.Expr.t list) (expr : Smtml.Expr.t) :
    Smtml.Expr.t =
  if List.is_empty e_vars then expr else Smtml.Expr.exists e_vars expr

(* Handles universal quantification of finite-support distributions.
   Gets the list of variables representing probabilities and return them,
   together with the constraint that they are >= 0 and sum 1. *)
let universal_distribution_to_vars (mu_name : identifier)
    (tau_output : basic_var_type) : Smtml.Expr.t list * Smtml.Expr.t =
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_prob_vars =
    all_support supp
    |> List.map ~f:(get_prob_of_outcome_name mu_name tau_output)
    |> List.map ~f:Smtml.Expr.symbol
  in
  let constrs =
    mk_and_all
      (mk_sum_1 all_prob_vars :: List.map all_prob_vars ~f:mk_between_0_1)
  in
  (all_prob_vars, constrs)

(** Wraps an expression in universal quantification for all universal variables
    in vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Encode_program_states.make_vars_accessors]. *)
let wrap_in_universal_vars (vars : variables_environment) (expr : Smtml.Expr.t)
    : Smtml.Expr.t =
  let u_vars, u_constrs =
    List.filter_map vars ~f:(fun (v, tau) ->
        match tau with
        | { var_type = TBasic var_type; qualifier = VarUniversal } ->
            Some (mk_basic_const var_type v |> leaves, Smtml.Expr.Bool.true_)
        | { var_type = TDistribution var_type; qualifier = VarUniversal } ->
            Some (universal_distribution_to_vars v var_type)
        | _ -> None)
    |> List.unzip
    |> fun (u_vars, u_constrs) -> (List.concat u_vars, mk_and_all u_constrs)
  in
  mk_forall_expr u_vars (Smtml.Expr.Bool.implies u_constrs expr)

(** Wraps an expression in existential quantification for all state variables in
    vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Encode_program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_exists_state ~(prefix : string) (vars : variables_environment)
    (expr : Smtml.Expr.t) : Smtml.Expr.t =
  let prog_vars =
    List.filter_map vars ~f:(fun (v, t) ->
        if is_program_variable_type t then
          mk_var_const t.var_type (prefix ^ v) |> Option.map ~f:leaves
        else None)
    |> List.concat
  in
  mk_exists_expr prog_vars (smt_simplify_bexpr_expr expr)
