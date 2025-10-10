(* Type checking for arithmetic expressions *)

open Parsing

val typecheck :
  File_parsing.variables_types -> Ast.aexpr -> (Ast.var_type, string) result
(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)

val check_subexpr_types :
  File_parsing.variables_types ->
  Ast.var_type list ->
  string ->
  Ast.aexpr ->
  Ast.aexpr ->
  (Ast.var_type, string) result
(** Check that the two given aexpr have the same type and that such type is in
    the allowed list *)
