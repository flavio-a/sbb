(* Type checking for arithmetic expressions *)

val typecheck :
  Assertions.Types.variables_types ->
  Assertions.Syntax.bexpr ->
  unit Base.Or_error.t
(** Check that a boolean expression is correctly defined given some variable
    typings. *)

val indexed_typecheck :
  Assertions.Types.variables_types ->
  Assertions.Syntax.indexed_bexpr ->
  unit Base.Or_error.t
(** Check that a boolean expression containing indexed subexpressions is
    correctly defined given some variable typings. *)
