(* Type checking for arithmetic expressions *)

open Assertions.Syntax
open Base.Or_error

val typecheck : Assertions.Types.variables_types -> aexpr -> basic_var_type t
(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)

val check_subexpr_types :
  Assertions.Types.variables_types ->
  basic_var_type list ->
  string ->
  aexpr ->
  aexpr ->
  basic_var_type t
(** Check that the two given aexpr have the same type and that such type is in
    the allowed list *)

val typecheck_operation :
  aexpr_bin_op -> basic_var_type -> basic_var_type -> basic_var_type t
(** Given an operation and the types of the two operands, computes the type of
    the result *)
