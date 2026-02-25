open! Base

let () =
  let filename = (Sys.get_argv ()).(1) in
  let parsed_file = My_parser.Parser_utils.parse_file filename in
  let vars1, p =
    parsed_file.p |> Ir.Transformations.sure_no_and
    |> Ir.Transformations.merge_and_dist parsed_file.variables_types
  in
  let vars2, q = parsed_file.q |> Ir.Transformations.merge_and_dist vars1 in
  Printf.sprintf "%s\n |-\n%s"
    (Ir.Printer.string_of_assertion p)
    (Ir.Printer.string_of_assertion q)
  |> Stdlib.print_endline;
  List.iter vars2 ~f:(fun (x, evt) ->
      Printf.sprintf "%s : %s" x (Ir.Environment.show_env_var_type evt)
      |> Stdlib.print_endline)
