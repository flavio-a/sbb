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
open Assertions.Program_states
open Prob_space_t

val add_state_constraints :
  Z3.context ->
  Z3.Solver.solver ->
  Smtencoding.Program_states.accessors_association ->
  Z3.Expr.expr ->
  prob_space ->
  atom ->
  unit
(** Given an expression representing the state, a probability space and one of
    its atoms, adds to the SMT solver constraints forcing the state to be in
    that atom *)

val sigmaalg_of_pure : variables_types -> bexpr -> sigma_alg

val sigmaalg_of_dist :
  variables_types -> indexed_aexpr -> distribution -> sigma_alg

val sigmaalg_of_sure : bexpr -> int -> sigma_alg
val sigmaalg_of_star : sigma_alg list -> sigma_alg

val sigmaalg_of_cond :
  distribution -> (value, sigma_alg) List.Assoc.t -> sigma_alg
