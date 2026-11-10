open Base

let () =
  let filename = (Sys.get_argv ()).(1) in
  let parsed_file = My_parser.Parser_utils.parse_file filename in
  let p =
    parsed_file.p |> Ir.Transformations.sure_no_and
    |> Ir.Transformations.merge_and_dist
  in
  let q =
    parsed_file.q |> Ir.Transformations.sure_no_and
    |> Ir.Transformations.merge_and_dist
  in
  Printf.sprintf "%s\n |-\n%s"
    (Ir.Printer.string_of_assertion p)
    (Ir.Printer.string_of_assertion q)
  |> Stdlib.print_endline;
  (* List.iter vars2 ~f:(fun (x, evt) ->
      Printf.sprintf "%s : %s" x (Ir.Types.show_annotated_var_type evt)
      |> Stdlib.print_endline); *)
  let p_precise_error =
    Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion p
  in
  let q_precise_error =
    Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion q
  in
  match (p_precise_error, q_precise_error) with
  | Error e, _ ->
      e
      |> Precise_assertions.Make_precise_assertion
         .error_of_precise_encoding_failure
      |> Error.tag ~tag:"P is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok _, Error e ->
      e
      |> Precise_assertions.Make_precise_assertion
         .error_of_precise_encoding_failure
      |> Error.tag ~tag:"Q is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok p_precise, Ok q_precise ->
      let ctx = Z3.mk_context [] in
      let p_pspace =
        Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
          parsed_file.variables_types p_precise
      in
      let q_pspace =
        Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
          parsed_file.variables_types q_precise
      in
      let solver = Z3.Solver.mk_simple_solver ctx in
      let result =
        Precise_assertions.Pspace_ordering.le ctx solver
          parsed_file.variables_types q_pspace p_pspace
      in
      result |> Z3.Solver.string_of_status |> Stdlib.print_endline
