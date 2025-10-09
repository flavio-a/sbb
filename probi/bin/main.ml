let () =
  let filename = Sys.argv.(1) in
  let parsed_file = Parsing.Parser_utils.parse_file filename in
  let typecheck = Typechecking.Typecheck.typecheck_parsed_file parsed_file in
  if Result.is_error typecheck then
    Printf.printf "Type error: %s\n" (Result.get_error typecheck)
  else (
    List.iter
      (fun (id, dist) ->
        Printf.printf "%s := %s\n" id
          (Parsing.Ast_printer.string_of_distribution dist))
      parsed_file.distribution_definitions;
    Printf.printf "%s\n  |- %s\n"
      (Parsing.Ast_printer.string_of_assertion parsed_file.p)
      (Parsing.Ast_printer.string_of_assertion parsed_file.q);
    flush stdout)
