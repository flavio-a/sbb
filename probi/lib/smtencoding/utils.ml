open Z3
open Base

let mk_real_of_float (ctx : Z3.context) (p : float) : Z3.Expr.expr =
  Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string p)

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
  | UNKNOWN -> failwith "Too hard for the SMT"

let is_unsat (solver : Solver.solver) (exprs : Expr.expr list) : bool =
  match Solver.check solver exprs with
  | SATISFIABLE -> false
  | UNSATISFIABLE -> true
  | UNKNOWN -> failwith "Too hard for the SMT"
