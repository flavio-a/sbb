(** Tries to solve a goal that is precise using the precise assertions encoding.
*)

open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Precise_assertions.Make_precise_assertion
open Precise_assertions.Prob_space
open Precise_assertions.Pspace_ordering
open State_t
open Properties
open Base
open Base.Result
open Base.Result.Let_syntax

type failure_reason = EVar | NotPrecise | SMTFailure
[@@deriving eq, show { with_path = false }]

type 'a or_failure = ('a, failure_reason) Result.t

let of_or_error : 'a Or_error.t -> 'a or_failure =
  map_error ~f:(Fn.const NotPrecise)

(** Converts a goal into a pair of assertions and a variables_environment. *)
let assertion_of_goal (vars : variables_environment)
    ({ lambda; gamma; p; q } : goal) :
    (variables_environment * assertion * assertion) or_failure =
  let make_id x var_type = (x, { var_type; qualifier = VarUniversal }) in
  let%bind vars, constrs =
    List.fold_result lambda ~init:(vars, []) ~f:(fun (vars, constrs) qid ->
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
      Star (p :: List.map (constrs @ gamma) ~f:(fun e -> Pure e |> aoat))
      |> aoat,
      q )

(** Tries to encode the goal as precise and solve it using the SMT-solver *)
let solve_goal_precise (ctx : Z3.context) (vars : variables_environment)
    (state : goal) : bool or_failure =
  let%bind _ = ok_if_true (is_precise state.p) ~error:NotPrecise in
  let%bind _ = ok_if_true (is_precise state.q) ~error:NotPrecise in
  let%bind vars', p, q = assertion_of_goal vars state in
  let%bind p_prec = precise_assertion_of_assertion p |> of_or_error in
  let%bind q_prec = precise_assertion_of_assertion q |> of_or_error in
  let p_pspace = probspace_of_precise_assertion ctx vars' p_prec in
  let q_pspace = probspace_of_precise_assertion ctx vars' q_prec in
  match le ctx vars' q_pspace p_pspace with
  | Z3.Solver.UNSATISFIABLE -> return false
  | Z3.Solver.UNKNOWN -> fail SMTFailure
  | Z3.Solver.SATISFIABLE -> return true
