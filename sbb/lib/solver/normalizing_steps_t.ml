(** Utils for step_output *)

open State_t
open Base
open Base.List.Let_syntax

type step_output = Fired of goal list | NotFired of goal [@@deriving eq]

type step = goal -> step_output
(** A solver step operates on a single goal. If it fires, it may produce
    multiple goals. *)

(** Lifts a partial function on goals to a step *)
let fire_of_partial ~(f : goal -> goal option) (x : goal) : step_output =
  match f x with None -> NotFired x | Some y -> Fired [ y ]

(** Lifts a function that returns the fired flat in a step *)
let fire_of_flag ~(f : goal -> goal * bool) (x : goal) : step_output =
  let y, fired = f x in
  if fired then Fired [ y ] else NotFired y

let step_output_to_list (output : step_output) : goal list =
  match output with Fired states -> states | NotFired state -> [ state ]

(** Applies step2 first, then step1 *)
let compose_step2 (step1 : step) (step2 : step) (state : goal) : step_output =
  match step2 state with
  | Fired states ->
      Fired (List.concat_map states ~f:(Fn.compose step_output_to_list step1))
  | NotFired state -> step1 state

let step_id = fun state -> NotFired state

let compose_steps (steps : step list) : step =
  List.fold steps ~init:step_id ~f:(Fn.flip compose_step2)

let is_fired (output : step_output) : goal list option =
  match output with Fired goals -> Some goals | NotFired _ -> None

(** Iterate a step as long as it fires *)
let iterate_while_fired ~(step : step) : goal -> step_output =
  let rec go (state : goal) : step_output =
    match step state with
    | Fired states -> Fired (states >>= Fn.compose step_output_to_list go)
    | NotFired state -> NotFired state
  in
  go
