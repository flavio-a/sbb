(** σ-algebras of precise assertions.

    This file contains utility functions to compute the σ-algebra of a precise
    assertion.

    For precise assertions we can compute directly the structure of the
    undelying minimal σ-algebra. This is useful both to ask queries to the SMT
    solver (because everything is first-order) and to do computation in OCaml.
*)

open Base
open Assertions.Types
open Assertions.Syntax
open Prob_space_t

val sigmaalg_of_pure : variables_types -> bexpr -> sigma_alg

val sigmaalg_of_dist :
  variables_types -> indexed_aexpr -> distribution -> sigma_alg

val sigmaalg_of_sure : bexpr -> int -> sigma_alg
val sigmaalg_of_star : sigma_alg list -> sigma_alg
