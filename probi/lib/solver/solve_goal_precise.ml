(** Tries to solve a goal that is precise using the precise assertions encoding.
*)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Freevars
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

(* Whether the encoding can name a variable of this type: for a distribution
   that means enumerating its support. *)
let enumerable (tau : var_type) : bool =
  match tau with
  | TDistribution tau_out ->
      support_of_finite_distribution_type tau_out |> Result.is_ok
  | TBasic _ -> true

(** Converts a goal into a pair of assertions and a variables_environment. *)
let assertion_of_goal ({ prog_vars; lambda; gamma; p; q } : goal) :
    (variables_environment * assertion * assertion) step_stmonad =
  let make_id x var_type = (x, { var_type; qualifier = VarUniversal }) in
  let program_vars =
    List.Assoc.map
      ~f:(fun var_type -> { var_type; qualifier = VarProgram })
      prog_vars
  in
  (* Everything the goal itself refers to. *)
  let mentioned =
    List.fold gamma
      ~init:(union (fv p) (fv q))
      ~f:(fun acc e -> union acc (fv_expr e))
  in
  let isnt_mentioned = Fn.non (mem mentioned) in
  let%bind vars, constrs =
    fold_step_output lambda ~init:(program_vars, [])
      ~f:(fun (vars, constrs) qid ->
        match qid with
        | QIUniversal (id, tau) ->
            (* The encoding represents a universal distribution as one real
               variable per outcome, quantified and constrained to sum to 1
               (see [Quantifiers_utils.universal_distribution_to_vars]). That
               needs the support to be finite and known; over eg. Distr(Int)
               there is no such set of variables, and the consumers of [vars]
               raise rather than answer.

               Such a quantifier only obstructs a goal that actually mentions
               it, though, and Λ can carry ones that no longer do: a
               conditioning `C v <- mu` contributes `v` at mu's *output* type,
               keeping mu alive in Λ while nothing in P, Q or Γ refers to it.
               Leaving it out of [vars] is then vacuous -- there is nothing to
               quantify over and nothing to constrain. It is only when the goal
               really does mention it that the goal is out of reach. *)
            if enumerable tau then return (vars @ [ make_id id tau ], constrs)
            else
              let%bind () =
                progress_if_true (isnt_mentioned id) ~error:PreciseNotEncodable
              in
              return (vars, constrs)
        | QISize id ->
            (* A universal Int, but with qualifier [VarSize] so that it gets
               the [n >= 1] constraint. *)
            return
              ( vars
                @ [ (id, { var_type = TBasic TInteger; qualifier = VarSize }) ],
                constrs )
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
let solve_entailment_precise (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (p_prec : precise_assertion)
    (q_prec : precise_assertion) : Z3.Solver.status =
  let p_pspace = probspace_of_precise_assertion ctx vars p_prec in
  let q_pspace = probspace_of_precise_assertion ctx vars q_prec in
  Z3.Solver.push solver;
  let res = le ctx solver vars q_pspace p_pspace in
  Z3.Solver.pop solver 1;
  res

let solve_goal_frame_inference (ctx : Z3.context) (solver : Z3.Solver.solver)
    (vars : variables_environment) (p_prec : precise_assertion)
    (q_prec : precise_assertion) : bool =
  let p', p_frames = compute_frame ctx vars p_prec q_prec in
  if List.is_empty p_frames then
    (* No frame found, so failure of the frame inference, will try to solve the whole goal *)
    false
  else
    match solve_entailment_precise ctx solver vars p' q_prec with
    | Z3.Solver.UNSATISFIABLE -> true
    | Z3.Solver.UNKNOWN -> false
    | Z3.Solver.SATISFIABLE -> false

(** Tries to encode the goal as precise and solve it using the SMT-solver. *)
let solve_goal_precise (ctx : Z3.context) (solver : Z3.Solver.solver)
    (state : goal) : unit step_stmonad =
  let%bind () = progress_if_true state.p.precise ~error:NotPrecise in
  let%bind () = progress_if_true state.q.precise ~error:NotPrecise in
  let%bind vars', p, q = assertion_of_goal state in
  let%bind p_prec = precise_assertion_of_assertion p |> of_precise_encoding in
  let%bind q_prec = precise_assertion_of_assertion q |> of_precise_encoding in
  (* Tries to solve with heuristic frame inference *)
  let solved_frame_inference =
    if (Local_config.get ()).frame_inference_timeout > 0 then
      solve_goal_frame_inference ctx solver vars' p_prec q_prec
    else false
  in
  if solved_frame_inference then return ()
  else
    (* If this fails, goes on with the full test *)
    match solve_entailment_precise ctx solver vars' p_prec q_prec with
    | Z3.Solver.UNSATISFIABLE -> return ()
    | Z3.Solver.UNKNOWN -> fail SMTFailure
    | Z3.Solver.SATISFIABLE ->
        (* Stdlib.print_endline "Model:";
        let model = Z3.Solver.get_model solver |> Option.value_exn in
        Z3.Model.to_string model |> Stdlib.print_endline; *)
        fail SMTNotValid
