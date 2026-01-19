let mk_bool_const (ctx : Z3.context) (b : bool) : Z3.Expr.expr =
  if b then Z3.Boolean.mk_true ctx else Z3.Boolean.mk_false ctx

let is_sat (solver : Z3.Solver.solver) (exprs : Z3.Expr.expr list) : bool =
  match Z3.Solver.check solver exprs with
  | SATISFIABLE -> true
  | UNSATISFIABLE -> false
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")

let is_unsat (solver : Z3.Solver.solver) (exprs : Z3.Expr.expr list) : bool =
  match Z3.Solver.check solver exprs with
  | SATISFIABLE -> false
  | UNSATISFIABLE -> true
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")
