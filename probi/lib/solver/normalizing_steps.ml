(** This file contains simplification steps that are always invertible and
    should always be used to reduce the state to a simpler(tm) state. *)

open State_t
open Steps_spec
open Fired_utils
open Base
open List.Let_syntax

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

(** Application engine for normalizing steps.

    Since they are all invertible, it's sound to just apply them repeatedly
    until none can be fired anymore. *)
let apply_normalizing_steps : goal -> goal list =
  let all_steps =
    [
      (* We always apply frame_persistent first and elim_persistent second *)
      frame_persistent;
      elim_persistent;
      (* Other steps *)
      c_cons;
      frame_cons;
      and_split;
    ]
  in
  let composed_step = compose_steps all_steps in
  let rec go (state : goal) : goal list =
    match composed_step state with
    | Fired states' -> states' >>= go
    | NotFired state -> [ state ]
  in
  go
