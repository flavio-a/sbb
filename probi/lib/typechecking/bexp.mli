(* Type checking for arithmetic expressions *)

open Parsing

val typecheck :
  File_parsing.variables_types -> Ast.bexpr -> Monadlib.ok_or_error
(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)
