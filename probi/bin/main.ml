open Base

let () =
  let filename = (Sys.get_argv ()).(1) in
  let parsed_file = My_parser.Parser_utils.parse_file filename in
  Printf.sprintf "%s\n |-\n%s"
    (Ir.Printer.string_of_assertion parsed_file.p)
    (Ir.Printer.string_of_assertion parsed_file.q)
  |> Stdlib.print_endline;
  let _context = parsed_file.assertion_definitions in
  let p_precise_error =
    Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion
      parsed_file.p
  in
  let q_precise_error =
    Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion
      parsed_file.q
  in
  match (p_precise_error, q_precise_error) with
  | Error e, _ ->
      e
      |> Error.tag ~tag:"P is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok _, Error e ->
      e
      |> Error.tag ~tag:"Q is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok p_precise, Ok q_precise ->
      let ctx = Z3.mk_context [] in
      let p_pspace =
        Option.value_exn ~message:"There's no valid minimal resource for p"
          (Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
             parsed_file.variables_types p_precise)
      in
      let q_pspace =
        Option.value_exn ~message:"There's no valid minimal resource for q"
          (Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
             parsed_file.variables_types q_precise)
      in
      let result =
        Precise_assertions.Pspace_ordering.le ctx parsed_file.variables_types
          q_pspace p_pspace
      in
      Printf.sprintf "%b" result |> Stdlib.print_endline
