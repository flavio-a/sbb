(* Type checking for arithmetic expressions *)

open Parsing

val typecheck :
  File_parsing.variables_types -> Assertions.Syntax.bexpr -> Monadlib.ok_or_error
(** Check that a boolean expression is correctly defined given some variable
    typings. *)

val indexed_typecheck :
  File_parsing.variables_types -> Assertions.Syntax.indexed_bexpr -> Monadlib.ok_or_error
(** Check that a boolean expression containing indexed subexpressions is
    correctly defined given some variable typings. *)
