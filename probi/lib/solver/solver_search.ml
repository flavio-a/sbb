(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t
open Step_output_monad
open Step_output_monad.S.Let_syntax
open Normalizing_steps
open Solve_goal_precise
open Solve_steps
open Mtime
open Mtime_clock
open Base

let myprint s =
  if (Local_config.get ()).print_steps then Stdlib.print_endline s else ()

(* Split the list on the first element that satisfies the predicate. That element is the head of the second list *)
let split_first ~(p : 'a -> bool) (xs : 'a list) : 'a list * 'a list =
  let pre, post =
    List.map xs ~f:(fun x -> (x, p x))
    |> List.split_while ~f:(fun (_, px) -> not px)
  in
  (List.map ~f:fst pre, List.map ~f:fst post)

(** Instantiate a conditioning variable in Λ, transforming the goal in a list of
    goals and solving them. *)
let instantiate_conditioning_var (x : identifier) (mu : distribution)
    (state : goal) : goal list step_stmonad =
  (* Splits lambda on conditioned variable x *)
  let above_x, below_x =
    split_first state.lambda ~p:(fun qi ->
        match qi with
        | QIConditioning (y, _) -> equal_identifier x y
        | _ -> false)
  in
  (* Removes x from lambda (if there is no x, fails) *)
  let%bind below_x =
    List.tl below_x |> of_option ~error:InstantiationNotPossible
  in
  (* Get the domain of x (if it can't, fails) *)
  let%bind x_domain =
    support_of_finite_distribution mu
    |> of_or_error
    |> map_unsolvable ~f:(Fn.const InstantiationNotPossible)
  in
  (* annotated_identifier for x *)
  let x_annotated : annotated_identifier =
    {
      id = x;
      idx = None;
      tau =
        {
          var_type = TBasic (output_type_of_distribution mu);
          qualifier = VarConditioning;
        };
    }
  in
  let replace_goal v : goal =
    {
      lambda = above_x @ below_x;
      gamma =
        (* Adds the constraint that mu(v) != 0 *)
        {
          expr =
            Binop
              ( NotEqual,
                { expr = ValR 0.; tau = TReal },
                { expr = ProbOf (mu, v); tau = TReal } );
          tau = TBoolean;
        }
        :: List.map state.gamma ~f:(fun e ->
            replace_var_expr x_annotated v e |> Or_error.ok_exn);
      p = replace_var x_annotated v state.p |> Or_error.ok_exn;
      q = replace_var x_annotated v state.q |> Or_error.ok_exn;
    }
  in
  List.map (all_support x_domain) ~f:replace_goal |> return

(** Instantiate the first conditioning on a domain of a given max size. *)
let instantiate_conditioning_max_size (state : goal) : goal list step_stmonad =
  let size = (Local_config.get ()).instantiation_max_size in
  let%bind x, mu =
    List.find_map state.lambda ~f:(fun qi ->
        match qi with
        | QIConditioning (x, mu) ->
            support_of_finite_distribution mu
            |> Result.ok
            |> Option.bind ~f:(fun supp ->
                if size_support supp <= size then Some (x, mu) else None)
        | _ -> None)
    |> of_option ~error:InstantiationNotPossible
  in
  instantiate_conditioning_var x mu state

(* Note that the search is currently not short-circuiting on lists, which makes
   no sense in terms of performances but it's nice for development of heuristics. *)
let solver_search (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_stmonad =
  (* The search normalizes at every step, then tries, in order:
     - step based on Q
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
        match instantiate_conditioning_max_size state info with
        | Solved info' -> Solved info' (* This should actually never happen *)
        | Progress (new_states, info') -> go_list new_states info'
        | Unsolvable _ -> (
            myprint ">>> Not solved with instantiation, failure";
            (* SMT is the last *)
            match solve_goal_precise ctx solver vars state info with
            | Unsolvable reason -> fail reason info
            | Solved info' | Progress ((), info') ->
                myprint ">>> Not solved with instantiation, solved with SMT";
                Solved info'))
  and go_list (states : goal list) : unit step_stmonad =
    (* Solvable iff all are solvable *)
    List.map states ~f:go |> all_solved
  in
  go state

(* Timed version of the solver search. Returns the result and the time. *)
let solver_search_timed (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (state : goal) : unit step_output * span =
  let clock = counter () in
  let output = solver_search ctx solver vars state |> run_step_state in
  let duration = count clock in
  (output, duration)
