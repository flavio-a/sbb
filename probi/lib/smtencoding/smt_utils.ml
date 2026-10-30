open Z3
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

let mk_sum_1 ctx es : Z3.Expr.expr =
  Z3.Boolean.mk_eq ctx (z3_1f ctx) (Z3.Arithmetic.mk_add ctx es)

(** The constraint every size variable satisfies, [n >= 1], for the Z3 integer
    [n]. Sizes carry it through their qualifier [VarSize] rather than through Γ,
    so each encoding that quantifies over a size adds it from here. *)
let mk_size_constraint ctx (n : Z3.Expr.expr) : Z3.Expr.expr =
  Z3.Arithmetic.mk_ge ctx n (Z3.Arithmetic.Integer.mk_numeral_i ctx 1)

let prob_of_bernoulli (ctx : Z3.context) (p : Z3.Expr.expr) (b : bool) :
    Z3.Expr.expr =
  if b then p
  else Z3.Arithmetic.mk_sub ctx [ z3_1f ctx; p ] |> z3_simplify_prob_expr

(** Return a Z3 expression encoding that exactly one of the given boolean
    expressions is true *)
let mk_exactly_one (ctx : context) (bool_exprs : Expr.expr list) : Expr.expr =
  let i0 = Arithmetic.Integer.mk_numeral_i ctx 0 in
  let i1 = Arithmetic.Integer.mk_numeral_i ctx 1 in
  let bool2int e = Boolean.mk_ite ctx e i1 i0 in
  Boolean.mk_eq ctx i1 (Arithmetic.mk_add ctx (List.map bool_exprs ~f:bool2int))

(** Simplifies an expression defining the inverse of a function *)
let z3_simplify_finv_expr ctx (e : Z3.Expr.expr) : Z3.Expr.expr =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "local_ctx") true;
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "push_ite_arith") true;
  Z3.Expr.simplify e None

(** Simplifies a boolean expression *)
let z3_simplify_bexpr_expr ctx (e : Z3.Expr.expr) : Z3.Expr.expr =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "elim_ite") false;
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "blast_distinct") true;
  Z3.Expr.simplify e (Some params)
