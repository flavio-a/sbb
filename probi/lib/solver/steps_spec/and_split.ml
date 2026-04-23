open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

let and_split (state : goal) : step_output =
  let { prog_vars; lambda; gamma; p; q } = state in
  let q = simplify_and_star q in
  match is_and q with
  | None -> NotFired state
  | Some qs ->
      (* Can only split ∧ if there are no existential variables in lambda *)
      if List.exists lambda ~f:is_existential_qi then NotFired state
      else
        Fired
          (List.map qs ~f:(fun q' -> { prog_vars; lambda; gamma; p; q = q' }))
