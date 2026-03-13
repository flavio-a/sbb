(** Tentative frame inference for precise assertions entailment.

    The frame inference process is heuristics. It only works if P is a * top
    level.

    It instantiates universal variables with random values and stores indicators
    [i_{at1,at2}] in actual SMT variables. After the solution, it looks in the
    model whether for some *-conjunct (E ~ μ) in P the association [i_{at1,at2}]
    is invariant over changing the atom from (E ~ μ). If that is the case, (E ~
    μ) is a candidate frame, so we check [P \ (E ~ μ) |- Q]. *)

open Ir.Types

(* open Atoms *)
open Prob_space_t
open Pspace_ordering
open Smtencoding.Program_states
open Smtencoding.Quantifiers_utils
open Base

let rec get_random_value (ctx : Z3.context) (tau : basic_var_type) :
    Z3.Expr.expr * Z3.Sort.sort =
  match tau with
  | TBoolean -> (Random.bool () |> Z3.Boolean.mk_val ctx, Z3.Boolean.mk_sort ctx)
  | TIntegerBounded n ->
      ( Random.int n |> Z3.Arithmetic.Integer.mk_numeral_i ctx,
        Z3.Arithmetic.Integer.mk_sort ctx )
  | TInteger ->
      ( Random.int 256 + 5321 |> Z3.Arithmetic.Integer.mk_numeral_i ctx,
        Z3.Arithmetic.Integer.mk_sort ctx )
  | TReal ->
      ( Random.float_range 0.05 20.0
        |> Float.to_string
        |> Z3.Arithmetic.Real.mk_numeral_s ctx,
        Z3.Arithmetic.Real.mk_sort ctx )
  | TPair (tau1, tau2) ->
      let vs1 = get_random_value ctx tau1 in
      let vs2 = get_random_value ctx tau2 in
      encode_pair_value ctx vs1 vs2

let get_random_distribution_probs (ctx : Z3.context)
    (prob_vars : Z3.Expr.expr list) : Z3.Expr.expr list =
  let n = List.length prob_vars in
  let samples =
    (* Randomly samples n - 1 numbers between 0 (exclusive) and 1. *)
    List.init (n - 1) ~f:(fun _ -> Random.float_range 0.005 1.0)
    (* Sort them *)
    |> List.sort ~compare:Float.compare
  in
  (* Probs are pair-wise differences of consecutive samples. *)
  let probs =
    List.map2_exn ~f:Float.( - ) samples (0.0 :: List.take samples (n - 2))
  in
  let vals =
    probs
    (* Make them into Z3 reals *)
    |> List.map ~f:Float.to_string
    |> List.map ~f:(Z3.Arithmetic.Real.mk_numeral_s ctx)
  in
  (* The last value is 1 - the others, so the sum is actually 1 *)
  let last =
    Z3.Arithmetic.mk_sub ctx (Z3.Arithmetic.Real.mk_numeral_i ctx 1 :: vals)
  in
  last :: vals

(** Assign a random value to each universal variable in vars. *)
let randomize_universal_vars (ctx : Z3.context) (vars : variables_environment) :
    Z3.Expr.expr list =
  let assignments : Z3.Expr.expr list =
    List.filter_map vars ~f:(fun (x, tau) ->
        match tau with
        | { var_type = TBasic var_type; qualifier = VarUniversal } ->
            let v, sort = get_random_value ctx var_type in
            Some [ Z3.Boolean.mk_eq ctx (Z3.Expr.mk_const_s ctx x sort) v ]
        | { var_type = TDistribution var_type; qualifier = VarUniversal } ->
            let prob_vars, _ = universal_distribution_to_vars ctx x var_type in
            let prob_vals = get_random_distribution_probs ctx prob_vars in
            Some (List.map2_exn prob_vars prob_vals ~f:(Z3.Boolean.mk_eq ctx))
        | _ -> None)
    |> List.concat
  in
  assignments

type le_random_output =
  | NotFound  (** Can't find values for which [p2] has a model *)
  | Failure  (** SMT failure/timeout at some point. *)
  | NotEntails
      (** It found values for which [p2] has a model but [p1] doesn't *)
  | Model of Z3.Model.model
      (** Found values for which both [p1] and [p2] have a model. *)

(* Utility function for le_random_universals *)
let le_random_universals_tail (ctx : Z3.context) solver accessors state_vars
    (p1 : prob_space) (p2 : prob_space) : le_random_output =
  (* We add inclusion_map, indicator variables and probabilities_match. *)
  let inclusion_map = mk_smt_inclusion_map ctx accessors state_vars p1 p2 in
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let indicators =
    inclusion_map.indicators
    |> List.map ~f:(fun (i2, is) ->
        ( i2,
          List.map is ~f:(fun (i1, e) ->
              let i_name = Printf.sprintf "!i_%n_%n" i1 i2 in
              let i_var = Z3.Expr.mk_const_s ctx i_name bool_sort in
              (i1, (i_var, Z3.Boolean.mk_eq ctx i_var e))) ))
  in
  let indicators_eqs =
    List.concat_map indicators ~f:(fun (_, is) ->
        List.map is ~f:(Fn.compose snd snd))
  in
  let probabilities_match = mk_probabilities_match ctx inclusion_map in
  Z3.Solver.add solver [ inclusion_map.encoding; probabilities_match ];
  Z3.Solver.add solver indicators_eqs;
  match Z3.Solver.check solver [] with
  | Z3.Solver.UNSATISFIABLE -> NotEntails
  | Z3.Solver.UNKNOWN -> Failure
  | Z3.Solver.SATISFIABLE ->
      Model (Z3.Solver.get_model solver |> Option.value_exn)

(** Encodes [p1 <= p2] with random values for universal variables.

    I'm interested in the cases where both [p1] and [p2] have a model.
    - If it finds values where [p2] doesn't have a model, reroll random values
      (a reasonable amount of times).
    - If it finds values where [p2] has a model but [p1] hasn't, then the
      entailment is false.
    - If it finds values where both have a model, computes inclusion_map and
      probabilities_match and return the model. *)
let le_random_universals (ctx : Z3.context) (vars : variables_environment)
    (p1 : prob_space) (p2 : prob_space) =
  (* Stdlib.print_endline "Starting randomized encoding..."; *)
  let accessors, state_vars = make_vars_accessors ~prefix:"_u_st_" ctx vars in
  let solver = Z3.Solver.mk_solver ctx None in
  let solver_params = Z3.Params.mk_params ctx in
  Z3.Params.add_int solver_params (Z3.Symbol.mk_string ctx "timeout") 100;
  Z3.Params.add_bool solver_params (Z3.Symbol.mk_string ctx "model") true;
  Z3.Solver.set_parameters solver solver_params;
  (* Adds has_model_p2 to the solver and looks for values satisfying it *)
  Z3.Solver.add solver [ p2.has_model_constraint accessors ];
  let random_assignments =
    List.find_map
      (List.init 5 ~f:(Fn.const ()))
      ~f:(fun () ->
        (* Gets an assignment *)
        let random_assignments = randomize_universal_vars ctx vars in
        Z3.Solver.push solver;
        (* Checks if the assignment validates has_model_p2 *)
        Z3.Solver.add solver random_assignments;
        match Z3.Solver.check solver [] with
        | Z3.Solver.UNSATISFIABLE | Z3.Solver.UNKNOWN ->
            (* UNSAT or UNKNOWN: remove current assignment and retries *)
            Z3.Solver.pop solver 1;
            None
        | Z3.Solver.SATISFIABLE ->
            (* We found the assignment, we return it and leave it in the solver *)
            Some random_assignments)
  in
  match random_assignments with
  | None -> NotFound
  | Some _ -> (
      (* Checks if the assignemnt validates has_model_p1 *)
      Z3.Solver.add solver [ p1.has_model_constraint accessors ];
      Z3.Params.add_int solver_params (Z3.Symbol.mk_string ctx "timeout") 1000;
      Z3.Solver.set_parameters solver solver_params;
      match Z3.Solver.check solver [] with
      | Z3.Solver.UNSATISFIABLE -> NotEntails
      | Z3.Solver.UNKNOWN -> Failure
      | Z3.Solver.SATISFIABLE ->
          le_random_universals_tail ctx solver accessors state_vars p1 p2)

(* TODO: add functions to inspect the model and look for *-conjuncts that are irrelevant. *)
