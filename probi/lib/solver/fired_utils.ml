(** Utils for step_output *)

open State_t
open Base

(** Lifts a partial function on goals to a step *)
let fire_of_partial ~(f : goal -> goal option) (x : goal) : step_output =
  match f x with None -> NotFired x | Some y -> Fired [ y ]

(** Lifts a function that returns the fired flat in a step *)
let fire_of_flag ~(f : goal -> goal * bool) (x : goal) : step_output =
  let y, fired = f x in
  if fired then Fired [ y ] else NotFired y

let step_output_to_list (output : step_output) : goal list =
  match output with Fired states -> states | NotFired state -> [ state ]

(** Applies step1 first, then step2. Note that this is the opposite order as
    usual composition *)
let compose_step2 (step1 : step) (step2 : step) (state : goal) : step_output =
  match step1 state with
  | Fired states ->
      Fired (List.concat_map states ~f:(Fn.compose step_output_to_list step2))
  | NotFired state -> step2 state

let step_id = fun state -> NotFired state

let compose_steps (steps : step list) : step =
  List.fold steps ~init:step_id ~f:compose_step2

let is_fired (output : step_output) : goal list option =
  match output with Fired goals -> Some goals | NotFired _ -> None
