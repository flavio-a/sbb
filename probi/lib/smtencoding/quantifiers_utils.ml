(* Description and utilities of SMT-solver states. *)

open Ir.Types
open Ir.Environemnt
open Ir.Distribution
open Encode_expr
open Program_states
open Symbolic_probabilities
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
    (tau_output : Ir.Types.basic_var_type) (constr : Expr.expr) :
    Expr.expr list * Expr.expr =
  let real_sort = Z3.Arithmetic.Real.mk_sort ctx in
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_prob_vars =
    all_support supp
    |> List.map ~f:(get_prob_of_outcome_name ctx mu_name tau_output)
    |> List.map ~f:(fun symb -> Z3.Expr.mk_const ctx symb real_sort)
  in
  let constrs =
    Z3.Boolean.mk_and ctx
      (constr :: mk_sum_1 ctx all_prob_vars
      :: List.map all_prob_vars ~f:(mk_between_0_1 ctx))
  in
  (all_prob_vars, constrs)

(** Wraps an expression in universal quantification for all universal variables
    in vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_universal_vars ~(prefix : string) (ctx : context)
    (vars : variables_environment) (expr : Expr.expr) : Expr.expr =
  let accessors, _ = make_vars_accessors ~prefix ctx vars in
  let u_vars, u_constrs =
    List.filter_map vars ~f:(fun (v, tau) ->
        match tau with
        | { var_type = TBasic var_type; qualifier = EnvVarUniversal constr } ->
            let var_sort = mk_basic_sort ctx var_type in
            Some
              ( [ Expr.mk_const_s ctx v var_sort ],
                encode_typed_expr ctx accessors constr |> fst )
        | {
         var_type = TDistribution var_type;
         qualifier = EnvVarUniversal constr;
        } ->
            let constr_z3 = encode_typed_expr ctx accessors constr |> fst in
            Some (universal_distribution_to_vars ctx v var_type constr_z3)
        | _ -> None)
    |> List.unzip
    |> fun (u_vars, u_constrs) -> (List.concat u_vars, u_constrs)
  in
  mk_forall_expr ctx u_vars
    ((Boolean.mk_implies ctx (Boolean.mk_and ctx u_constrs)) expr)

(** Wraps an expression in existential quantification for all state variables in
    vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_exists_state ~(prefix : string) (ctx : context)
    (vars : variables_environment) (expr : Expr.expr) : Expr.expr =
  let prog_vars =
    List.filter_map vars ~f:(fun (v, t) ->
        if is_program_variable_type t then
          let var_sort = get_variable_sort ctx t.var_type |> Option.value_exn in
          Some (Expr.mk_const_s ctx (prefix ^ v) var_sort)
        else None)
  in
  mk_exists_expr ctx prog_vars (z3_simplify_bexpr_expr ctx expr)
