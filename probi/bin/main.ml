let () =
  let filename = Sys.argv.(1) in
  let parsed_file = Parsing.Parser_utils.parse_file filename in
  let typecheck = Typechecking.Typecheck.typecheck_parsed_file parsed_file in
  if Result.is_error typecheck then
    Printf.printf "Type error: %s\n" (Result.get_error typecheck)
  else (
    Printf.printf "%s\n |-\n%s\n"
      (Assertions.Printer.string_of_assertion parsed_file.p)
      (Assertions.Printer.string_of_assertion parsed_file.q);
    flush stdout)
