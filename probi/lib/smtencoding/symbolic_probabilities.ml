(* Utils to work with symbolic expression representing probabilities *)

open Ir.Types
open Ir.Expr
open Ir.Distribution
open Utils
open Base

let z3_0f ctx = mk_real_of_float ctx 0.0
let z3_1f ctx = mk_real_of_float ctx 1.0

let z3_simplify_prob_expr (e : Z3.Expr.expr) : Z3.Expr.expr =
  Z3.Expr.simplify e None

let mk_between_0_1 ctx e : Z3.Expr.expr =
  Z3.Boolean.mk_and ctx
    [
      Z3.Arithmetic.mk_le ctx (z3_0f ctx) e;
      Z3.Arithmetic.mk_le ctx e (z3_1f ctx);
    ]

let mk_null ctx e : Z3.Expr.expr = Z3.Boolean.mk_eq ctx (z3_0f ctx) e

let mk_nonnull ctx e : Z3.Expr.expr =
  Z3.Boolean.mk_distinct ctx [ z3_0f ctx; e ]

let mk_sum_1 ctx es : Z3.Expr.expr =
  Z3.Boolean.mk_eq ctx (z3_1f ctx) (Z3.Arithmetic.mk_add ctx es)

let prob_of_bernoulli (ctx : Z3.context) (p : Z3.Expr.expr) (b : bool) :
    Z3.Expr.expr =
  if b then p
  else Z3.Arithmetic.mk_sub ctx [ z3_1f ctx; p ] |> z3_simplify_prob_expr

(** Produces the name of the variable that represents the probability of a given
    outcome for a named distribution. *)
let get_prob_of_outcome_name (ctx : Z3.context) (mu_name : identifier)
    (tau_output : basic_var_type) (v : Ir.Program_states.value) :
    Z3.Symbol.symbol =
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_supp = all_support supp in
  if List.mem ~equal:Ir.Program_states.equal_value all_supp v then
    Z3.Symbol.mk_string ctx
      ("%prob_" ^ mu_name ^ "_" ^ Ir.Program_states.show_value v)
  else
    raise
      (Failure
         "Can't compute the probability of a value that is not in the support")

(** Computes the probability of a given outcome for a given distribution *)
let probability_of_outcome (ctx : Z3.context) (mu : distribution)
    (v : Ir.Program_states.value) : Z3.Expr.expr =
  match (mu, v) with
  | BernoulliF p, BooleanV b ->
      let p = mk_real_of_float ctx p in
      prob_of_bernoulli ctx p b
  | BernoulliI x, BooleanV b ->
      let p = Z3.Arithmetic.Real.mk_const_s ctx x.id in
      prob_of_bernoulli ctx p b
  | Uniform n, IntegerV v ->
      if 0 <= v && v < n then
        Z3.Arithmetic.mk_div ctx (z3_1f ctx)
          (mk_real_of_float ctx (Float.of_int n))
      else z3_0f ctx
  | Id { id; tau; idx = _ }, v -> (
      match tau with
      | { var_type = TDistribution tau_output; qualifier = VarUniversal _ } ->
          Z3.Expr.mk_const ctx
            (get_prob_of_outcome_name ctx id tau_output v)
            (Z3.Arithmetic.Real.mk_sort ctx)
      | { var_type = TBasic _; _ } ->
          raise (Failure "This shouldn't happen if it typechecks")
      | { var_type = TDistribution _; qualifier = _ } ->
          raise
            (Failure
               "Can't compute probability of non-universal distribution \
                variable"))
  | _ ->
      raise
        (Failure
           "Can't compute the probability of a value that is not in the support")
