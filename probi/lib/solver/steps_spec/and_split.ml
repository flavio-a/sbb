open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

let and_split ({ lambda; gamma; p; q } : goal) : step_output =
  let q = simplify_and_star q in
  match is_and q with
  | None -> NotFired { lambda; gamma; p; q }
  | Some qs ->
      (* Can only split ∧ if there are no existential variables in lambda *)
      if List.exists lambda ~f:is_existential_qi then
        NotFired { lambda; gamma; p; q }
      else Fired (List.map qs ~f:(fun q' -> { lambda; gamma; p; q = q' }))
