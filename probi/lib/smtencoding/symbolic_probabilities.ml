(* Utils to work with symbolic expression representing probabilities *)

open Ir.Expr
open Base

let mk_real_of_float (ctx : Z3.context) (p : float) : Z3.Expr.expr =
  Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string p)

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

let prob_of_bernoulli (ctx : Z3.context) (p : Z3.Expr.expr) (b : bool) :
    Z3.Expr.expr =
  if b then p
  else Z3.Arithmetic.mk_sub ctx [ z3_1f ctx; p ] |> z3_simplify_prob_expr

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
  | _ ->
      raise
        (Failure "Probabilities of unspecified distributions not implemented")
