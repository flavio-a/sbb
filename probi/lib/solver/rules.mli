(** This file contains rules for simplification of the goal *)

open State

type rule = context -> single_goal -> single_goal * bool
(** A rule operates on a single goal. First it checks for applicability (which
    may change the annotations in the state), and then if possible it fires. The
    additional boolean records whether the rule was fired or not. *)

(* ========================== Invertible rules ============================== *)

(** FRAME-ELIM + FRAME-CONS

    This function looks for frames and decides whether to store them in Γ, drop
    them or not do anything. *)
val frame_cons : rule

(** C-INTRO *)
val c_intro : rule