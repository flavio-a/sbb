(* Type checking for arithmetic expressions *)

val typecheck :
  Assertions.Types.variables_types -> Assertions.Syntax.aexpr -> (Assertions.Syntax.basic_var_type, string) result
(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)

val check_subexpr_types :
  Assertions.Types.variables_types ->
  Assertions.Syntax.basic_var_type list ->
  string ->
  Assertions.Syntax.aexpr ->
  Assertions.Syntax.aexpr ->
  (Assertions.Syntax.basic_var_type, string) result
(** Check that the two given aexpr have the same type and that such type is in
    the allowed list *)
