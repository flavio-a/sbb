(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Transformations
open My_parser.Parsed_file_t
open State_t
open Step_output_monad
open Solver_search
open Mtime
open Mtime_clock
open Base

(** Produces initial goal from the result of the parser *)
let goal_of_parsed_file (parsed_file : parsed_file_ir) :
    variables_environment * goal =
  let p' = parsed_file.p |> sure_no_and |> merge_and_dist in
  let lambda, program_vars =
    List.partition_map parsed_file.variables_types ~f:(fun (id, x) ->
        match x.qualifier with
        | VarConditioning | VarExistential ->
            Printf.sprintf
              "Variable %s in parsed file has qualifier %s, but should be a \
               program or universal variable"
              id
              (show_var_qualifier x.qualifier)
            |> failwith
        | VarProgram -> Second (id, x)
        | VarUniversal -> First (QIUniversal (id, x.var_type)))
  in
  let goal = { lambda; gamma = []; p = p'; q = parsed_file.q } in
  (program_vars, goal)

(** Timed version of the solver search. Returns the result and the time. *)
let solver_search_timed (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_output * span =
  let clock = counter () in
  let output = solver_search ctx solver vars state |> run_step_state in
  let duration = count clock in
  (output, duration)
