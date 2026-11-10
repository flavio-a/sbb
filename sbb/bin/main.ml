open Solver.Step_output_monad
open Solver.Solver_interface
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

let run filename : unit =
  if not (Stdlib.Sys.file_exists filename) then
    Printf.sprintf "No such file: %s" filename |> Stdlib.print_endline
  else
    let z3_threads = (Local_config.get ()).z3_threads in
    if z3_threads > 1 then (
      Z3.set_global_param "parallel.enable" "true";
      Z3.set_global_param "parallel.threads.max" (Int.to_string z3_threads));
    let parsed_file = My_parser.Parser_utils.parse_file filename in
    Printf.sprintf "%s\n |-\n%s"
      (Ir.Printer.string_of_assertion parsed_file.p)
      (Ir.Printer.string_of_assertion parsed_file.q)
    |> Stdlib.print_endline;
    let ctx =
      Z3.mk_context
        [
          ("timeout", Int.to_string (Local_config.get ()).precise_solver_timeout);
        ]
    in
    let solver = Z3.Solver.mk_simple_solver ctx in
    let goal = goal_of_parsed_file parsed_file in
    let result, duration = solver_search_timed ctx solver goal in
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
