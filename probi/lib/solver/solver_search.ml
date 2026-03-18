(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open State_t
open Solve_step_monad
open Normalizing_steps
open Solve_goal_precise
open Solve_steps
open Base

let myprint = Stdlib.print_endline
(* let myprint = Fn.const () *)

(* Note that the search is currently not short-circuiting on lists, which makes
   no sense in terms of performances but it's nice for development of heuristics. *)
let solver_search (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_output =
  (* The search normalizes at every step, then tries, in order:
     - step based on Q
     - instantiation of conditioning
     - SMT-solving
   *)
  let rec go (state : goal) : unit step_output =
    apply_normalizing_steps state |> List.map ~f:go_normalized |> all_solved
  and go_normalized (state : goal) : unit step_output =
    (* Step q, commit to it *)
    myprint ">>> Trying to solve with make_step_q";
    myprint (Printer.string_of_goal state);
    match make_step_q ctx vars state with
    | Solved ->
        myprint ">>> Solved with make_step_q";
        Solved
    | Progress new_state ->
        myprint ">>> make_step_q found something, recursion";
        go new_state
    | Unsolvable _ -> (
        myprint ">>> Not solved, trying instantiation";
        (* Instantiate conditionings, commit to it *)
        match instantiate_conditioning_max_size 32 state with
        | Solved -> Solved (* This should actually never happen *)
        | Progress new_states -> go_list new_states
        | Unsolvable _ -> (
            (* SMT is the last *)
            myprint ">>> Not solved, trying SMT";
            match
              solve_goal_precise ~frame_inference:false ctx solver vars state
            with
            | Unsolvable reason ->
                myprint ">>> Not solved, failing";
                fail reason
            | Solved | Progress () ->
                myprint ">>> Solved";
                Solved))
  and go_list (states : goal list) : unit step_output =
    (* Solvable iff all are solvable *)
    List.map states ~f:go |> all_solved
  in
  go state
