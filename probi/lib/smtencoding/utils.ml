open Z3
open Base

let mk_bool_const (ctx : context) (b : bool) : Expr.expr =
  if b then Boolean.mk_true ctx else Boolean.mk_false ctx

(** Return a Z3 expression encoding that exactly one of the given boolean
    expressions is true *)
let mk_exactly_one (ctx : context) (bool_exprs : Expr.expr list) : Expr.expr =
  let i0 = Arithmetic.Integer.mk_numeral_i ctx 0 in
  let i1 = Arithmetic.Integer.mk_numeral_i ctx 1 in
  let bool2int e = Boolean.mk_ite ctx e i1 i0 in
  Boolean.mk_eq ctx i1 (Arithmetic.mk_add ctx (List.map bool_exprs ~f:bool2int))

let is_sat (solver : Solver.solver) (exprs : Expr.expr list) : bool =
  match Solver.check solver exprs with
  | SATISFIABLE -> true
  | UNSATISFIABLE -> false
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")

let is_unsat (solver : Solver.solver) (exprs : Expr.expr list) : bool =
  match Solver.check solver exprs with
  | SATISFIABLE -> false
  | UNSATISFIABLE -> true
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")
