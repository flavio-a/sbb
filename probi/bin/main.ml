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
  let ctx = Z3.mk_context [] in
  let get_result =
    Solve_goal_precise.solve_goal_precise ctx parsed_file.variables_types
  in
  let goals = Normalizing_steps.apply_normalizing_steps goal in
  let results =
    goals
    |> List.map ~f:(fun g -> (g, get_result g))
    |> List.filter_map ~f:(fun (g, r) ->
        match r with
        | Result.Ok true -> None
        | Result.Ok false -> Some (g, None)
        | Result.Error e -> Some (g, Some e))
  in
  if List.is_empty results then Stdlib.print_endline "true"
  else
    List.iter results ~f:(fun (g, r) ->
        (match r with
          | Some reason ->
              Printf.sprintf "Goal not solved because of %s:\n %s"
                (show_failure_reason reason)
                (show_goal g)
          | None -> Printf.sprintf "Goal false: %s" (show_goal g))
        |> Stdlib.print_endline)
