(* Type checking for arithmetic expressions *)

open Assertions.Types
open Assertions.Syntax
open Base

val typecheck :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_types ->
  bexpr ->
  unit Or_error.t
(** Check that a boolean expression is correctly defined given some variable
    typings. *)

val indexed_typecheck : variables_types -> indexed_bexpr -> unit Or_error.t
(** Check that a boolean expression containing indexed subexpressions is
    correctly defined given some variable typings. *)
