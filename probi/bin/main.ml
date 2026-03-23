open Solver
open Solver.State_t
open Cmdliner
open Base

let run filename =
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
  let ctx =
    Z3.mk_context
      [ ("timeout", Int.to_string (Config.get ()).z3_global_timeout) ]
  in
  let solver = Z3.Solver.mk_simple_solver ctx in
  Solver_search.solver_search ctx solver parsed_file.variables_types goal
  |> show_unit_step_output |> Stdlib.print_endline

let cmd =
  Cmd.v
    (Cmd.info "Bluebell solver")
    Term.(
      const (fun (filename, cfg) ->
          Config.init cfg;
          run filename)
      $ Config.term)

let () = Stdlib.exit (Cmd.eval cmd)
