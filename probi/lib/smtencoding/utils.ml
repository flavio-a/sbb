
let is_sat (solver : Z3.Solver.solver) : bool =
  match Z3.Solver.check solver [] with
  | SATISFIABLE -> true
  | UNSATISFIABLE -> false
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")

let is_unsat (solver : Z3.Solver.solver) : bool =
  match Z3.Solver.check solver [] with
  | SATISFIABLE -> false
  | UNSATISFIABLE -> true
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")
