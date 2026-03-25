open Solver
open Solver.State_t
open Solver.Step_output_monad
open Cmdliner
open Mtime
open Base

let print_duration (duration : span) : string =
  let duration_ns = Span.to_uint64_ns duration in
  let seconds = Int64.( /% ) duration_ns 1_000_000_000L |> Int64.to_string in
  let ms =
    (Int64.( % ) duration_ns 1_000_000_000L |> Int64.to_int_trunc) / 1_000_000
  in
  Printf.sprintf "%s.%03d" seconds ms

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
      [
        ("timeout", Int.to_string (Local_config.get ()).precise_solver_timeout);
      ]
  in
  let solver = Z3.Solver.mk_simple_solver ctx in
  let result, duration =
    Solver_search.solver_search_timed ctx solver parsed_file.variables_types
      goal
  in
  show_unit_step_output result |> Stdlib.print_endline;
  if (Local_config.get ()).time_solver then
    Printf.sprintf "Time taken by the solver: %ss" (print_duration duration)
    |> Stdlib.print_endline

let cmd =
  Cmd.v (Cmd.info "mysolver")
    Term.(
      const (fun (filename, cfg) ->
          Local_config.init cfg;
          run filename)
      $ Local_config.term)

let () = Stdlib.exit (Cmd.eval cmd)
