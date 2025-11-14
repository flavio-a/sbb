let () =
  let filename = Sys.argv.(1) in
  let parsed_file = Parsing.Parser_utils.parse_file filename in
  Printf.printf "%s\n |-\n%s\n"
    (Assertions.Printer.string_of_assertion parsed_file.variables_types
       parsed_file.p)
    (Assertions.Printer.string_of_assertion parsed_file.variables_types
       parsed_file.q);
  flush stdout
