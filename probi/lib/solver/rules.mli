(** This file contains rules for simplification of the goal *)

type rule
(** A rule operates on a single goal. First it checks for applicability (which
    may change the annotations in the state), and then if possible it fires. The
    additional boolean records whether the rule was fired or not. *)

(* ========================== Invertible rules ============================== *)

val frame_cons : rule
(** FRAME-ELIM + FRAME-CONS

    This function looks for frames and decides whether to store them in Γ, drop
    them or not do anything. *)

val c_intro : rule
(** C-INTRO *)

val c_cons : rule
(** C-CONS

    non invertible *)
