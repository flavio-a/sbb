open Base

let () =
  let filename = (Sys.get_argv ()).(1) in
  let parsed_file = My_parser.Parser_utils.parse_file filename in
  Printf.sprintf "%s\n |-\n%s"
    (Assertions.Printer.string_of_assertion parsed_file.variables_types
       parsed_file.p)
    (Assertions.Printer.string_of_assertion parsed_file.variables_types
       parsed_file.q)
  |> Stdlib.print_endline;
  let context =
    List.Assoc.map ~f:Solver.Solver_assertions.solver_of_syntax
      parsed_file.assertion_definitions
  in
  let p_solver = Solver.Solver_assertions.solver_of_syntax parsed_file.p in
  let q_solver = Solver.Solver_assertions.solver_of_syntax parsed_file.q in
  let is_precise_p : bool = Solver.Properties.is_precise context p_solver in
  let is_precise_q : bool = Solver.Properties.is_precise context q_solver in
  if not (is_precise_p && is_precise_q) then Stdlib.print_endline "not precise"
  else
    let ctx = Z3.mk_context [] in
    let p_pspace =
      Option.value_exn ~message:"There's not valid minimal resource for p"
        (Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
           parsed_file.variables_types "p" p_solver)
    in
    let q_pspace =
      Option.value_exn ~message:"There's not valid minimal resource for q"
        (Precise_assertions.Prob_space.probspace_of_precise_assertion ctx
           parsed_file.variables_types "q" q_solver)
    in
    let result =
      Precise_assertions.Pspace_ordering.le ctx parsed_file.variables_types
        q_pspace p_pspace
    in
    Printf.sprintf "%b" result |> Stdlib.print_endline
