(* Basic type-checking: makes sure all definitions are bound enough *)

val distribution_output_type :
  Assertions.Types.variables_types ->
  Assertions.Types.distribution_definitions ->
  Assertions.Syntax.distribution ->
  (Assertions.Types.var_type, string) result

val typecheck_parsed_file :
  Parsing.File_parsing.parsed_file -> (unit, string) result
