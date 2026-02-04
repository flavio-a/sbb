(** This file contains rules for simplification of the goal *)

open State_t
open Rules_spec

(* ========================== Invertible rules ============================== *)

(** FRAME-ELIM + FRAME-CONS

    This function looks for frames and decides whether to store them in Γ, drop
    them or not do anything. *)
let frame_cons = Frame_cons.frame_cons

(** C-INTRO *)
let c_intro : rule = C_intro.c_intro

(* ======================== Non-invertible rules ============================ *)

(** C-CONS *)
let c_cons : rule = C_cons.c_cons
