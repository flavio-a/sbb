(** Tries to solve a goal that is precise using the precise assertions encoding.
*)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Environment
open Precise_assertions.Make_precise_assertion
open Precise_assertions.Prob_space
open Precise_assertions.Pspace_ordering
open State_t
open Base
open Base.Option.Let_syntax

(** Converts a goal into a pair of assertions and a variables_environment. *)
let assertion_of_goal (vars : variables_environment)
    ({ lambda; gamma; p; q } : goal) :
    (variables_environment * assertion * assertion) option =
  let make_id x var_type =
    ( x,
      {
        var_type;
        qualifier = EnvVarUniversal { expr = ValB true; tau = TBoolean };
      } )
  in
  let%bind vars, constrs =
    List.fold lambda
      ~init:(Some (vars, []))
      ~f:(fun vars qid ->
        let%bind vars, constrs = vars in
        match qid with
        | QIUniversal (id, tau) -> return (vars @ [ make_id id tau ], constrs)
        | QIExistential _ -> None
        | QIConditioning (id, eta) ->
            return
              ( vars @ [ make_id id (TBasic (output_type_of_distribution eta)) ],
                (* TODO add eta(v) != 0 as constraint. Requires encoding of expr mu(v) where v is a variable, not a value. *)
                constrs ))
  in
  return
    ( vars,
      Star (p :: List.map (constrs @ gamma) ~f:(fun e -> Pure e |> aoat))
      |> aoat,
      q )

(** Tries to encode the goal as precise and solve it using the SMT-solver *)
let solve_goal_precise (ctx : Z3.context) (vars : variables_environment)
    (state : goal) : bool option =
  let%bind _ = Option.some_if (Properties.is_precise state.p) () in
  let%bind _ = Option.some_if (Properties.is_precise state.q) () in
  let%bind vars', p, q = assertion_of_goal vars state in
  let%bind p_prec = precise_assertion_of_assertion p |> Or_error.ok in
  let%bind q_prec = precise_assertion_of_assertion q |> Or_error.ok in
  let p_pspace = probspace_of_precise_assertion ctx vars' p_prec in
  let q_pspace = probspace_of_precise_assertion ctx vars' q_prec in
  return (le ctx vars' q_pspace p_pspace)
