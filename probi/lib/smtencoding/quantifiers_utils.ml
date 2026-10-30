(* Description and utilities of SMT-solver states. *)

open Ir.Types
open Ir.Distribution
open Smt_utils
open Encode_program_states
open Encode_distributions
open Z3
open Base

(** Wraps an expression in a universal quantification, taking care of empty list
    of variables. Uses defaults for all the extra parameters. *)
let mk_forall_expr (ctx : context) (u_vars : Expr.expr list) (expr : Expr.expr)
    : Expr.expr =
  if List.length u_vars = 0 then expr
  else
    Quantifier.expr_of_quantifier
      (Quantifier.mk_forall_const ctx u_vars expr None [] [] None None)

(** Wraps an expression in a existential quantification, taking care of empty
    list of variables. Uses defaults for all the extra parameters. *)
let mk_exists_expr (ctx : context) (e_vars : Expr.expr list) (expr : Expr.expr)
    : Expr.expr =
  if List.length e_vars = 0 then expr
  else
    Quantifier.expr_of_quantifier
      (Quantifier.mk_exists_const ctx e_vars expr None [] [] None None)

(* Handles universal quantification of finite-support distributions.
   Gets the list of variables representing probabilities and return them,
   together with the constraint that they are >= 0 and sum 1. *)
let universal_distribution_to_vars (ctx : context) (mu_name : identifier)
    (tau_output : basic_var_type) : Expr.expr list * Expr.expr =
  let real_sort = Arithmetic.Real.mk_sort ctx in
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_prob_vars =
    all_support supp
    |> List.map ~f:(get_prob_of_outcome_name ctx mu_name tau_output)
    |> List.map ~f:(fun symb -> Expr.mk_const ctx symb real_sort)
  in
  let constrs =
    Boolean.mk_and ctx
      (mk_sum_1 ctx all_prob_vars
      :: List.map all_prob_vars ~f:(mk_between_0_1 ctx))
  in
  (all_prob_vars, constrs)

(** Wraps an expression in universal quantification for all universal variables
    in vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Encode_program_states.make_vars_accessors]. *)
let wrap_in_universal_vars (ctx : context) (vars : variables_environment)
    (expr : Expr.expr) : Expr.expr =
  let u_vars, u_constrs =
    List.filter_map vars ~f:(fun (v, tau) ->
        Option.some_if
          (equal_var_qualifier VarUniversal tau.qualifier
          || equal_var_qualifier VarSize tau.qualifier)
          (match tau.var_type with
          | TBasic var_type ->
              (* TODO: to understand if I should include constraints for, eg. bounded integers *)
              let constr =
                (* A size variable is an Int that is always >= 1. *)
                if equal_var_qualifier VarSize tau.qualifier then
                  Z3.Arithmetic.mk_ge ctx
                    (as_scalar (mk_basic_const ctx var_type v))
                    (Z3.Arithmetic.Integer.mk_numeral_i ctx 1)
                else Boolean.mk_true ctx
              in
              (leaves (mk_basic_const ctx var_type v), constr)
          | TDistribution var_type ->
              universal_distribution_to_vars ctx v var_type))
    |> List.unzip
    |> fun (u_vars, u_constrs) ->
    (List.concat u_vars, Boolean.mk_and ctx u_constrs)
  in
  mk_forall_expr ctx u_vars ((Boolean.mk_implies ctx u_constrs) expr)

(** Wraps an expression in existential quantification for all state variables in
    vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Encode_program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_exists_state ~(prefix : string) (ctx : context)
    (vars : variables_environment) (expr : Expr.expr) : Expr.expr =
  let prog_vars =
    List.filter_map vars ~f:(fun (v, t) ->
        if is_program_vartype t then
          mk_var_const ctx t.var_type (prefix ^ v) |> Option.map ~f:leaves
        else None)
    |> List.concat
  in
  mk_exists_expr ctx prog_vars (z3_simplify_bexpr_expr ctx expr)
