(* Type checking for arithmetic expressions *)

open Lib.Result_monad

val typecheck :
  Assertions.Types.variables_types -> Assertions.Syntax.bexpr -> ok_or_error
(** Check that a boolean expression is correctly defined given some variable
    typings. *)

val indexed_typecheck :
  Assertions.Types.variables_types -> Assertions.Syntax.indexed_bexpr -> ok_or_error
(** Check that a boolean expression containing indexed subexpressions is
    correctly defined given some variable typings. *)
