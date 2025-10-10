(* Basic type-checking: makes sure all definitions are bound enough *)

val distribution_output_type :
  Types.variables_types ->
  Parsing.File_parsing.distribution_definitions ->
  Parsing.Ast.distribution ->
  (Types.var_type, string) result

val typecheck_parsed_file :
  Parsing.File_parsing.parsed_file -> (unit, string) result
