(* Basic type-checking: makes sure all definitions are bound enough *)
(* 
type ok_or_error = (unit, string) result

val check_distribution_definitions :
  File_parsing.variables_types ->
  File_parsing.distribution_definitions ->
  ok_or_error
(** Checks that a list of distribution definitions works with respect to a given
    variable typing (non-recursive definitions only, must be sorted) *)

val check_single_assertion_definitions :
  File_parsing.variables_types ->
  File_parsing.distribution_definitions ->
  File_parsing.assertion_definitions ->
  Ast.assertion ->
  ok_or_error
(** Check that one assertion is correctly defined given some variable typings,
    some distribution definitions and some other assertion definitions. *)

val check_assertion_definitions :
  File_parsing.variables_types ->
  File_parsing.distribution_definitions ->
  File_parsing.assertion_definitions ->
  ok_or_error
(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *) *)

val typecheck_parsed_file : Parsing.File_parsing.parsed_file -> (unit, string) result
