open Ir.Assertions
open State_t
open Normalizing_steps_t

(* Solve the goal if Q is trivial

  This includes |true|, [true], empty * and ∧ *)
let solve_true (state : goal) : step_output =
  if
    match_true state.q
    || equal_assertion state.q (Star [] |> aoat)
    || equal_assertion state.q (And [] |> aoat)
  then Fired []
  else NotFired state
