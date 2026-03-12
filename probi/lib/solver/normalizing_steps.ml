(** This file contains simplification steps that are always invertible and
    should always be used to reduce the state to a simpler(tm) state. *)

open State_t
open Steps_spec
open Normalizing_steps_t
open Base

(* C-CONS when P/Q have the same expression *)
let c_cons : step = C_cons.c_cons ~only_invertible:true

(* FRAME-PERSISTENT *)
let frame_persistent : step = Frame_persistent.frame_persistent

(* ELIM-PERSISTENT *)
let elim_persistent : step = Elim_persistent.elim_persistent

(* FRAME-CONS with the side condition on variables. Also known as VAR-SPLIT *)
let frame_cons : step = fun state -> NotFired state

(* AND-SPLIT *)
let and_split : step = And_split.and_split

(* EXISTS-PREMISE *)
let exists_premise : step = Exists_premise.exists_premise

(* AS-REWRITE *)
let as_rewrite : step = As_rewrite.as_rewrite

(* REMOVE-VARIABLE *)
let remove_variables : step = Remove_variables.remove_variables

(* REMOVE-TRUE *)
let remove_true : step = Remove_true.remove_true

(** Application engine for normalizing steps.

    Since they are all invertible, it's sound to just apply them repeatedly
    until none can be fired anymore. *)
let apply_normalizing_steps (state : goal) : goal list =
  let all_steps =
    [
      (* We always apply frame_persistent first and elim_persistent second *)
      frame_persistent;
      elim_persistent;
      (* Other steps *)
      c_cons;
      frame_cons;
      and_split;
      exists_premise;
      (* We always conclude by rewriting and then eliminating variables *)
      as_rewrite;
      remove_variables;
      remove_true;
    ]
  in
  let composed_step = compose_steps all_steps in
  state |> iterate_while_fired ~step:composed_step |> step_output_to_list
