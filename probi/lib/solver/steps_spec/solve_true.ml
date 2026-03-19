open Ir.Assertions
open State_t
open Normalizing_steps_t

(* Solve the goal if Q is |true| or [true] *)
let solve_true (state : goal) : step_output =
  if match_true state.q then Fired [] else NotFired state
