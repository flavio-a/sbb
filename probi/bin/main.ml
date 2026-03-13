open Solver
open Solver.State_t
open Base

let () =
  let filename = (Sys.get_argv ()).(1) in
  Z3.set_global_param "parallel.enable" "true";
  Z3.set_global_param "parallel.threads.max" "4";
  let parsed_file = My_parser.Parser_utils.parse_file filename in
  Printf.sprintf "%s\n |-\n%s"
    (Ir.Printer.string_of_assertion parsed_file.p)
    (Ir.Printer.string_of_assertion parsed_file.q)
  |> Stdlib.print_endline;
  let p' =
    parsed_file.p |> Ir.Transformations.sure_no_and
    |> Ir.Transformations.merge_and_dist
  in
  let goal = { lambda = []; gamma = []; p = p'; q = parsed_file.q } in
  let ctx = Z3.mk_context [ ("timeout", "10000") ] in
  let solver = Z3.Solver.mk_simple_solver ctx in
  Solver_search.solver_search ctx solver parsed_file.variables_types goal
  |> show_step_output Unit.pp |> Stdlib.print_endline
