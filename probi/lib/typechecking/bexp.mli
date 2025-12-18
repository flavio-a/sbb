(* Type checking for arithmetic expressions *)

val typecheck :
  Assertions.Types.variables_types -> Assertions.Syntax.bexpr -> Utils.Result_monad.ok_or_error
(** Check that a boolean expression is correctly defined given some variable
    typings. *)

val indexed_typecheck :
  Assertions.Types.variables_types -> Assertions.Syntax.indexed_bexpr -> Utils.Result_monad.ok_or_error
(** Check that a boolean expression containing indexed subexpressions is
    correctly defined given some variable typings. *)
