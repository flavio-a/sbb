(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Assertions
open State_t
open Step_output_monad
open Normalizing_steps
open Solve_goal_precise
open Solve_steps
open Base

let myprint s =
  if (Local_config.get ()).print_steps then Stdlib.print_endline s else ()

(** Whether the ordinary, first-match-wins distribution search may push a
    distribution forward along a function. Off in [PFBacktracking] mode, where
    the rule is offered as backtrackable alternatives instead. *)
let push_forward_inline () : bool =
  match (Local_config.get ()).push_forward with
  | PFInline -> true
  | PFOff | PFBacktracking -> false

(** The mirror of {!push_forward_inline}: whether push-forward matches are
    enumerated as alternatives for the search to backtrack over. *)
let push_forward_backtracking () : bool =
  match (Local_config.get ()).push_forward with
  | PFBacktracking -> true
  | PFOff | PFInline -> false

let solver_search (ctx : Z3.context) (solver : Z3.Solver.solver) (state : goal)
    : unit step_stmonad =
  (* The search normalizes at every step, then tries, in order:
     - step based on Q + recursion
     - push-forward alternatives, with backtracking (only in that mode)
     - instantiation of conditioning
     - SMT-solving
   *)
  let rec go (state : goal) : unit step_stmonad =
    apply_normalizing_steps state |> List.map ~f:go_normalized |> all_solved
  and go_normalized (state : goal) (info : step_info) : unit step_output =
    (* Step q, commit to it *)
    myprint ">>>>>>>>>";
    myprint (Printer.string_of_goal state);
    myprint ">>> Trying to solve with make_step_q";
    match make_step_q ~push_forward:(push_forward_inline ()) ctx state info with
    | Progress (new_state, info') ->
        if equal_assertion pure_true new_state.q then
          myprint ">>> Solved with make_step_q"
        else myprint ">>> make_step_q found something, recursion";
        go new_state info'
    | Unsolvable _ -> (
        (* The indep-split first: its guard already demands that both halves
           match by the ordinary rules, so it is the more conservative move of
           the two. Not the cheaper one, though: the guard's probes skip the
           push-forward rule but still run UNIF-TRANS, and so still pay its
           invertibility queries. *)
        match
          Option_utils.first_some_thunk (try_indep_split state info) (fun () ->
              try_push_forward state info)
        with
        | Some solved -> solved
        | None -> (
            myprint ">>> Not solved with make_step_q, trying instantiation";
            (* Instantiate conditionings, commit to it *)
            match instantiate_conditioning_max_size ~strategy:go state info with
            | Progress ((), info') ->
                myprint ">>> Solved with instantiation";
                Progress ((), info')
            | Unsolvable _ -> (
                myprint ">>> Not solved with instantiation, failure";
                (* SMT is the last *)
                match solve_goal_precise ctx solver state info with
                | Unsolvable reason -> fail reason info
                | Progress ((), info') ->
                    myprint ">>> Not solved with instantiation, solved with SMT";
                    Progress ((), info'))))
  (* Tries each alternative in turn, keeping the first whose subtree closes.
     Unlike every other step here these do not commit: an alternative either
     takes a premise leaf away or decides an independence, so a wrong choice is
     a dead end rather than a slower path, and there is no telling which is
     which without trying. Backtracking costs nothing to undo -- [step_info] is
     threaded through the arguments, so a branch that fails leaves nothing
     behind. *)
  and try_alternatives ~(name : string) (alternatives : goal step_stmonad list)
      (info : step_info) : unit step_output option =
    match alternatives with
    | [] -> None
    | alternatives ->
        myprint
          (Printf.sprintf
             ">>> Not solved with make_step_q, trying %d %s alternatives"
             (List.length alternatives) name);
        List.find_mapi alternatives ~f:(fun i alternative ->
            myprint (Printf.sprintf ">>> %s alternative %d" name i);
            match alternative info with
            | Unsolvable _ -> None
            | Progress (new_state, info') -> (
                match go new_state info' with
                | Unsolvable _ ->
                    myprint
                      (Printf.sprintf ">>> %s alternative %d is a dead end" name
                         i);
                    None
                | Progress ((), info'') ->
                    myprint
                      (Printf.sprintf ">>> Solved with %s alternative %d" name i);
                    Some (Progress ((), info''))))
  and try_push_forward (state : goal) (info : step_info) :
      unit step_output option =
    if not (push_forward_backtracking ()) then None
    else
      try_alternatives ~name:"push-forward"
        (Push_forward_step.make_step_q_alternatives ctx state)
        info
  and try_indep_split (state : goal) (info : step_info) :
      unit step_output option =
    try_alternatives ~name:"indep-split"
      (Indep_split_step.make_step_q_alternatives ctx state)
      info
  in
  go state
