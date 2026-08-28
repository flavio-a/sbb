(** Tries to solve a goal that is precise using the precise assertions encoding.
*)

open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Precise_assertions.Precise_assertion
open Precise_assertions.Make_precise_assertion
open Precise_assertions.Prob_space
open Precise_assertions.Pspace_ordering
open Precise_assertions.Search_frame
open State_t
open Step_output_monad
open Step_output_monad.S.Let_syntax
open Base

(** Converts a goal into a pair of assertions and a variables_environment. *)
let assertion_of_goal ({ prog_vars; lambda; gamma; p; q } : goal) :
    (variables_environment * assertion * assertion) step_stmonad =
  let make_id x var_type = (x, { var_type; qualifier = VarUniversal }) in
  let program_vars =
    List.Assoc.map
      ~f:(fun var_type -> { var_type; qualifier = VarProgram })
      prog_vars
  in
  let%bind vars, constrs =
    fold_step_output lambda ~init:(program_vars, [])
      ~f:(fun (vars, constrs) qid ->
        match qid with
        | QIUniversal (id, tau) -> return (vars @ [ make_id id tau ], constrs)
        | QIExistential _ -> fail EVar
        | QIConditioning (id, eta) ->
            return
              ( vars @ [ make_id id (TBasic (output_type_of_distribution eta)) ],
                (* TODO add eta(v) != 0 as constraint. Requires encoding of expr
                   mu(v) where v is a variable, not a value. *)
                constrs ))
  in
  return
    ( vars,
      Star (p :: List.map (constrs @ gamma) ~f:(fun e -> Sure e |> aoat))
      |> aoat,
      q )

(** Solves a precise entailment with SMT solver *)
let solve_entailment_precise (solver : Smtencoding.Smt_utils.Z3Batch.t)
    (vars : variables_environment) (p_prec : precise_assertion)
    (q_prec : precise_assertion) : [ `Sat | `Unsat | `Unknown ] =
  let p_pspace = probspace_of_precise_assertion vars p_prec in
  let q_pspace = probspace_of_precise_assertion vars q_prec in
  Smtencoding.Smt_utils.Z3Batch.push solver;
  let res = le solver vars q_pspace p_pspace in
  Smtencoding.Smt_utils.Z3Batch.pop solver 1;
  res

let solve_goal_frame_inference (solver : Smtencoding.Smt_utils.Z3Batch.t)
    (vars : variables_environment) (p_prec : precise_assertion)
    (q_prec : precise_assertion) : bool =
  let p', p_frames = compute_frame vars p_prec q_prec in
  if List.is_empty p_frames then
    (* No frame found, so failure of the frame inference, will try to solve the whole goal *)
    false
  else
    match solve_entailment_precise solver vars p' q_prec with
    | `Unsat -> true
    | `Unknown -> false
    | `Sat -> false

(** Tries to encode the goal as precise and solve it using the SMT-solver. *)
let solve_goal_precise (solver : Smtencoding.Smt_utils.Z3Batch.t) (state : goal)
    : unit step_stmonad =
  let%bind () = progress_if_true state.p.precise ~error:NotPrecise in
  let%bind () = progress_if_true state.q.precise ~error:NotPrecise in
  let%bind vars', p, q = assertion_of_goal state in
  let%bind p_prec = precise_assertion_of_assertion p |> of_or_error in
  let%bind q_prec = precise_assertion_of_assertion q |> of_or_error in
  (* Tries to solve with heuristic frame inference *)
  let solved_frame_inference =
    if (Local_config.get ()).frame_inference_timeout > 0 then
      solve_goal_frame_inference solver vars' p_prec q_prec
    else false
  in
  if solved_frame_inference then return ()
  else
    (* If this fails, goes on with the full test *)
    match solve_entailment_precise solver vars' p_prec q_prec with
    | `Unsat -> return ()
    | `Unknown -> fail SMTFailure
    | `Sat ->
        (* Stdlib.print_endline "Model:";
        let model = Smtencoding.Smt_utils.Z3Batch.model solver |> Option.value_exn in
        Smtml.Model.to_string model |> Stdlib.print_endline; *)
        fail SMTNotValid
