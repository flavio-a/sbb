(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open State_t
open Solve_step_monad
open Solve_step_monad.S.Let_syntax
open Normalizing_steps
open Solve_goal_precise
open Solve_steps
open Base

let print_endline = Stdlib.print_endline
(* let print_endline = Fn.const () *)

let solver_search (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_output =
  (* The search normalizes at every step, then tries, in order:
     - step based on Q
     - instantiation of conditioning boolean variables
     - SMT-solving
   *)
  let rec go (state : goal) : unit step_output =
    apply_normalizing_steps state |> List.map ~f:go_normalized |> all_solved
  and go_normalized (state : goal) : unit step_output =
    (* Step q, commit to it *)
    print_endline ">>> Trying to solve with make_step_q";
    print_endline (Printer.string_of_goal state);
    match make_step_q ctx vars state with
    | Solved ->
        print_endline ">>> Solved with make_step_q";
        return ()
    | Progress new_state ->
        print_endline ">>> make_step_q found something, recursion";
        go new_state
    | Unsolvable _ -> (
        print_endline ">>> Not solved, trying instantiation";
        (* Instantiate conditionings, doesn't commit to it *)
        match instantiate_conditioning_max_size 32 state >>= go_list with
        | Solved ->
            print_endline ">>> Solved with instantiation";
            return ()
        | Progress () ->
            print_endline ">>> Solved with instantiation";
            return ()
        | Unsolvable _ -> (
            (* SMT is the last *)
            print_endline ">>> Not solved, trying SMT";
            let res = solve_goal_precise ctx solver vars state in
            match res with
            | Unsolvable _ ->
                print_endline ">>> Not solved, failing";
                res
            | Solved | Progress _ ->
                print_endline ">>> Solved";
                res))
  and go_list (states : goal list) : unit step_output =
    (* Solvable iff all are solvable *)
    List.map states ~f:go |> all_solved
  in
  go state
