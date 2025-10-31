(* Type checking for arithmetic expressions *)

open Parsing

val typecheck :
  File_parsing.variables_types -> Assertions.Syntax.aexpr -> (Assertions.Syntax.var_type, string) result
(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)

val check_subexpr_types :
  File_parsing.variables_types ->
  Assertions.Syntax.var_type list ->
  string ->
  Assertions.Syntax.aexpr ->
  Assertions.Syntax.aexpr ->
  (Assertions.Syntax.var_type, string) result
(** Check that the two given aexpr have the same type and that such type is in
    the allowed list *)
