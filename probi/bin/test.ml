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
      |> Error.tag ~tag:"P is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok _, Error e ->
      e
      |> Error.tag ~tag:"Q is not precise"
      |> Error.to_string_hum |> Stdlib.print_endline
  | Ok p_precise, Ok q_precise ->
      let p_pspace =
        Precise_assertions.Prob_space.probspace_of_precise_assertion
          parsed_file.variables_types p_precise
      in
      let q_pspace =
        Precise_assertions.Prob_space.probspace_of_precise_assertion
          parsed_file.variables_types q_precise
      in
      let solver = Smtencoding.Smt_utils.Z3Batch.create () in
      let result =
        Precise_assertions.Pspace_ordering.le solver parsed_file.variables_types
          q_pspace p_pspace
      in
      (match result with
        | `Sat -> "satisfiable"
        | `Unsat -> "unsatisfiable"
        | `Unknown -> "unknown")
      |> Stdlib.print_endline
