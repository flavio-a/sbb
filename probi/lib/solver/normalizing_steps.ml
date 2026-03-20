(** This file contains simplification steps that are always invertible and
    should always be used to reduce the state to a simpler(tm) state. *)

open State_t
open Steps_spec
open Normalizing_steps_t
open Base

(* FRAME-CONS with the side condition on variables. Also known as VAR-SPLIT *)
let frame_cons : step = fun state -> NotFired state

(** Application engine for normalizing steps.

    Since they are all invertible, it's sound to just apply them repeatedly
    until none can be fired anymore. *)
let apply_normalizing_steps (state : goal) : goal list =
  let all_steps =
    [
      (* We always apply frame_persistent first and elim_persistent second *)
      Frame_persistent.frame_persistent;
      Elim_persistent.elim_persistent;
      (* Other steps *)
      C_cons.c_cons ~only_invertible:true;
      frame_cons;
      And_split.and_split;
      Exists_premise.exists_premise;
      (* We rewrite and then eliminate variables *)
      As_rewrite.as_rewrite;
      Remove_variables.remove_variables;
      Remove_true.remove_true;
      (* Last step, we solve every goal that is just true *)
      Solve_true.solve_true;
    ]
  in
  let composed_step = compose_steps all_steps in
  state |> iterate_while_fired ~step:composed_step |> step_output_to_list
