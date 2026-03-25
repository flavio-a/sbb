(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open State_t
open Step_output_monad
open Normalizing_steps
open Solve_goal_precise
open Solve_steps
open Mtime
open Mtime_clock
open Base

let myprint s =
  if (Local_config.get ()).print_steps then Stdlib.print_endline s else ()

let solver_search (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_stmonad =
  (* The search normalizes at every step, then tries, in order:
     - step based on Q + recursion
     - instantiation of conditioning
     - SMT-solving
   *)
  let rec go (state : goal) : unit step_stmonad =
    apply_normalizing_steps state |> List.map ~f:go_normalized |> all_solved
  and go_normalized (state : goal) (info : step_info) : unit step_output =
    (* Step q, commit to it *)
    myprint ">>> Trying to solve with make_step_q";
    myprint (Printer.string_of_goal state);
    match make_step_q ctx vars state info with
    | Solved info' ->
        myprint ">>> Solved with make_step_q";
        Solved info'
    | Progress (new_state, info') ->
        myprint ">>> make_step_q found something, recursion";
        go new_state info'
    | Unsolvable _ -> (
        myprint ">>> Not solved with make_step_q, trying instantiation";
        (* Instantiate conditionings, commit to it *)
        match instantiate_conditioning_max_size ~strategy:go state info with
        | Solved info' | Progress ((), info') ->
            (* This should actually never happen *)
            myprint ">>> Solved with instantiation";
            Solved info'
        | Unsolvable _ -> (
            myprint ">>> Not solved with instantiation, failure";
            (* SMT is the last *)
            match solve_goal_precise ctx solver vars state info with
            | Unsolvable reason -> fail reason info
            | Solved info' | Progress ((), info') ->
                myprint ">>> Not solved with instantiation, solved with SMT";
                Solved info'))
  in
  go state

(* Timed version of the solver search. Returns the result and the time. *)
let solver_search_timed (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_output * span =
  let clock = counter () in
  let output = solver_search ctx solver vars state |> run_step_state in
  let duration = count clock in
  (output, duration)
