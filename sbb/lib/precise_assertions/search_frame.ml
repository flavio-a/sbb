(** Tentative frame inference for precise assertions entailment.

    The frame inference process is heuristics. It only works if P is a * top
    level.

    It instantiates universal variables with random values and stores indicators
    [i_{at1,at2}] in actual SMT variables. After the solution, it looks in the
    model whether for some *-conjunct (E ~ μ) in P the association [i_{at1,at2}]
    is invariant over changing the atom from (E ~ μ). If that is the case, (E ~
    μ) is a candidate frame, so we check [P \ (E ~ μ) ⊢ Q]. *)

open Ir.Types
open Smtencoding.Smt_utils
open Smtencoding.Encode_program_states
open Smtencoding.Quantifiers_utils
open Atoms
open Precise_assertion
open Prob_space_t
open Prob_space
open Pspace_ordering
open Base
open Base.Result.Let_syntax

(** A random value of type [tau]; [None] if the type has a symbolic bound, for
    which no concrete value can be drawn. *)
let rec get_random_value (ctx : Z3.context) (tau : basic_var_type) :
    encoded_value option =
  match tau with
  | TBoolean -> Some (Scalar (Random.bool () |> Z3.Boolean.mk_val ctx))
  | TIntegerBounded (BConst n) ->
      Some (Scalar (Random.int n |> Z3.Arithmetic.Integer.mk_numeral_i ctx))
  | TIntegerBounded (BVar _) -> None
  | TInteger ->
      Some
        (Scalar (Random.int 256 + 5321 |> Z3.Arithmetic.Integer.mk_numeral_i ctx))
  | TReal ->
      (* We expect floats to be probabilities in disguise *)
      Some
        (Scalar
           (Random.float_range 0.05 1.0
           |> Float.to_string
           |> Z3.Arithmetic.Real.mk_numeral_s ctx))
  | TPair (tau1, tau2) ->
      Option.bind (get_random_value ctx tau1) ~f:(fun v1 ->
          Option.map (get_random_value ctx tau2) ~f:(fun v2 -> Pair (v1, v2)))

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

(** Assign a random value to each universal variable in vars. [None] if some
    variable has no concrete random value (symbolic bound). *)
let randomize_universal_vars (ctx : Z3.context) (vars : variables_environment) :
    Z3.Expr.expr list option =
  let assignments : Z3.Expr.expr list option list =
    List.filter_map vars ~f:(fun (x, tau) ->
        match tau with
        | { qualifier = VarSize; _ } ->
            (* Types depend on a size, so it can't be sampled independently. *)
            Some None
        | { var_type = TBasic var_type; qualifier = VarUniversal } ->
            Some
              (Option.map (get_random_value ctx var_type) ~f:(fun v ->
                   let ev = mk_basic_const ctx var_type x in
                   [ equal_encoded ctx ev v ]))
        | { var_type = TDistribution var_type; qualifier = VarUniversal } ->
            let prob_vars, _ = universal_distribution_to_vars ctx x var_type in
            let prob_vals = get_random_distribution_probs ctx prob_vars in
            Some
              (Some
                 (List.map2_exn prob_vars prob_vals ~f:(Z3.Boolean.mk_eq ctx)))
        | _ -> None)
  in
  Option.map (Option.all assignments) ~f:List.concat

let get_indicator_name (i1 : int) (i2 : int) : string =
  Printf.sprintf "!i_%n_%n" i1 i2

type le_random_failure =
  | NotFound  (** Can't find values for which [p2] has a model *)
  | Failure  (** SMT failure/timeout at some point. *)
  | NotEntails
      (** It found values for which [p2] has a model but [p1] doesn't *)

(** Encodes [p1 <= p2] with random values for universal variables.

    I'm interested in the cases where both [p1] and [p2] have a model.
    - If it finds values where [p2] doesn't have a model, reroll random values
      (a reasonable amount of times).
    - If it finds values where [p2] has a model but [p1] hasn't, then the
      entailment is false.
    - If it finds values where both have a model, computes inclusion_map and
      probabilities_match and return the model. *)
let le_random_universals (ctx : Z3.context) (vars : variables_environment)
    (p1 : prob_space) (p2 : prob_space) :
    (Z3.Model.model, le_random_failure) Result.t =
  (* Stdlib.print_endline "Starting randomized encoding..."; *)
  let accessors, state_vars = make_vars_accessors ~prefix:"_u_st_" ctx vars in
  let solver = Z3.Solver.mk_solver ctx None in
  let solver_params = Z3.Params.mk_params ctx in
  Z3.Params.add_int solver_params
    (Z3.Symbol.mk_string ctx "timeout")
    ((Local_config.get ()).frame_inference_timeout / 10);
  Z3.Params.add_bool solver_params (Z3.Symbol.mk_string ctx "model") true;
  Z3.Solver.set_parameters solver solver_params;
  (* Adds has_model_p2 to the solver and looks for values satisfying it *)
  Z3.Solver.add solver [ p2.has_model_constraint accessors ];
  let%bind _random_assignments =
    List.find_map
      (List.init 5 ~f:(Fn.const ()))
      ~f:(fun () ->
        (* Gets an assignment *)
        (* Symbolic sizes can't be randomized: no assignment, so we decline *)
        Option.bind (randomize_universal_vars ctx vars)
          ~f:(fun random_assignments ->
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
                Some random_assignments))
    |> Result.of_option ~error:NotFound
  in
  (* Checks if the assignemnt validates has_model_p1 *)
  Z3.Solver.add solver
    [ p1.has_model_constraint accessors |> z3_simplify_bexpr_expr ctx ];
  Z3.Params.add_int solver_params
    (Z3.Symbol.mk_string ctx "timeout")
    (Local_config.get ()).frame_inference_timeout;
  Z3.Solver.set_parameters solver solver_params;
  let solver_res = Z3.Solver.check solver [] in
  let%bind _ =
    match solver_res with
    | Z3.Solver.UNSATISFIABLE -> Result.fail NotEntails
    | Z3.Solver.UNKNOWN -> Result.fail Failure
    | Z3.Solver.SATISFIABLE -> Result.return ()
  in
  (* We add inclusion_map, indicator variables and probabilities_match. *)
  let inclusion_map = mk_smt_inclusion_map ctx accessors state_vars p1 p2 in
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let indicators =
    inclusion_map.indicators
    |> List.map ~f:(fun (i2, is) ->
        ( i2,
          List.map is ~f:(fun (i1, e) ->
              let i_name = get_indicator_name i1 i2 in
              let i_var = Z3.Expr.mk_const_s ctx i_name bool_sort in
              (i1, (i_var, Z3.Boolean.mk_eq ctx i_var e))) ))
  in
  let indicators_eqs =
    List.concat_map indicators ~f:(fun (_, is) ->
        List.map is ~f:(fun (_, (_, e)) -> z3_simplify_bexpr_expr ctx e))
  in
  let probabilities_match = mk_probabilities_match ctx inclusion_map in
  Z3.Solver.add solver indicators_eqs;
  Z3.Solver.add solver
    ([ inclusion_map.encoding; probabilities_match ]
    |> List.map ~f:(z3_simplify_bexpr_expr ctx));
  let solver_res = Z3.Solver.check solver [] in
  match solver_res with
  | Z3.Solver.UNSATISFIABLE -> Result.fail NotEntails
  | Z3.Solver.UNKNOWN -> Result.fail Failure
  | Z3.Solver.SATISFIABLE ->
      Result.return (Z3.Solver.get_model solver |> Option.value_exn)

type indicators_values = (int, (int, bool) List.Assoc.t) List.Assoc.t

(** Returns a list of evaluations of indicators. Parameters are the number of
    atoms in p1 and p2, respectively. Output is stored in a two-level
    associative list. The first level is the index of at2, the second the index
    of at1. *)
let extract_indicators (ctx : Z3.context) (model : Z3.Model.model) (n1 : int)
    (n2 : int) : indicators_values =
  let bool_sort = Z3.Boolean.mk_sort ctx in
  List.init n2 ~f:(fun i2 ->
      ( i2,
        List.init n1 ~f:(fun i1 ->
            let v =
              Z3.FuncDecl.mk_const_decl_s ctx (get_indicator_name i1 i2)
                bool_sort
              |> Z3.Model.get_const_interp model
              |> Option.value_exn |> Z3.Boolean.is_true
            in
            (i1, v)) ))

(** Given (the index of) an atom in at2, gets the index of atom at1 that
    contains it. *)
let get_containing_atom (indicators_values : indicators_values) (i2 : int) : int
    =
  List.Assoc.find_exn ~equal:Int.equal indicators_values i2
  |> List.find_map_exn ~f:(fun (i1, ind) -> Option.some_if ind i1)

let drop_jth (n : int) (j : int) (at : atom) : atom =
  let rec list_drop_nth (n : int) (xs : 'a list) : 'a list =
    let tl = List.tl_exn xs in
    if Int.equal n 0 then tl else List.hd_exn xs :: list_drop_nth (n - 1) tl
  in
  match_atom_list n (fun ats -> AtList (list_drop_nth j ats)) at

(** Given the index j of a *-disjunct in P2, checks whether the association from
    atoms of P2 to atoms of P1 doesn't depend on the specific choice of the atom
    for that disjunct. *)
let is_resource_unused (indicators_values : indicators_values)
    (p2_atoms : atoms_set) (j : int) : (bool, unit) Result.t =
  let%bind p2_atoms_set =
    match p2_atoms with
    | ASFinite _ | ASPair _ -> Result.fail ()
    | ASList atoms_set_list -> return atoms_set_list
  in
  let n2 = List.length p2_atoms_set in
  let%map _ =
    Result.ok_if_true
      (List.nth_exn p2_atoms_set j |> num_atoms |> fun n -> n > 1)
      ~error:()
  in
  (* To check if index j is useless, we first split atoms on the j-th coordinate.
     Ie. in a group we have all the atoms that _differ_ only on the j-th coordinate. *)
  let atoms2_groups =
    all_atoms_of p2_atoms
    |> List.mapi ~f:(fun i2 at2 -> (drop_jth n2 j at2, i2))
    |> Hashtbl.of_alist_multi (module AtomHelpers) ~growth_allowed:false
  in
  (* Then, for each group, we check that all the atoms in a group are mapped to the same atom of p2 *)
  Hashtbl.for_all atoms2_groups ~f:(fun ats ->
      (* Check that all the at2 in ats are mapped to the same at2 *)
      List.map ats ~f:(fun i2 -> get_containing_atom indicators_values i2)
      |> List.all_equal ~equal:Int.equal
      |> Option.is_some)

let compute_frame_inner1 (ctx : Z3.context) (vars : variables_environment)
    (p : precise_assertion) (q : precise_assertion) :
    (Z3.Model.model * precise_assertion * precise_assertion, unit) Result.t =
  let u_err r = Result.map_error ~f:(Fn.const ()) r in
  let%bind _ = Result.ok_if_true (List.is_empty p.conds) ~error:() in
  let p_pspace = probspace_of_precise_assertion ctx vars p in
  let q_pspace = probspace_of_precise_assertion ctx vars q in
  let%bind model = le_random_universals ctx vars q_pspace p_pspace |> u_err in
  return (model, p, q)

let compute_frame_inner2 (ctx : Z3.context) (vars : variables_environment)
    (model : Z3.Model.model) (p : precise_assertion) (q : precise_assertion) :
    precise_assertion * precise_assertion_leaf list =
  let p_pspace_atoms = (probspace_of_precise_assertion ctx vars p).atoms in
  let q_pspace_atoms = (probspace_of_precise_assertion ctx vars q).atoms in
  let indicators_values =
    extract_indicators ctx model (num_atoms q_pspace_atoms)
      (num_atoms p_pspace_atoms)
  in
  (* For each assertion in ps, checks if it's unused *)
  let leaves_unused, leaves_p =
    List.mapi p.ps ~f:(fun i p_leaf -> (i, p_leaf))
    |> List.partition_map ~f:(fun (j, p_leaf) ->
        let is_unused =
          is_resource_unused indicators_values p_pspace_atoms j
          |> Result.ok
          |> Option.value ~default:false
        in
        if is_unused then First p_leaf else Second p_leaf)
  in
  ({ conds = []; ps = leaves_p }, leaves_unused)

(** Checks which resources can be framed in P ⊢ Q.

    If P is not a *-disjunct top-level, doesn't do anything. If P = P1 * P2 *
    ... * Pn is a *-disjunct, looks for which resources Pi are unused. Returns P
    without the unused resources and the list of unused resource.

    IMPORTANT: this algorithm is heuristics. There is no guarantee that the
    computed frame is correct, it should always be checked by other means. *)
let compute_frame (ctx : Z3.context) (vars : variables_environment)
    (p : precise_assertion) (q : precise_assertion) :
    precise_assertion * precise_assertion_leaf list =
  match compute_frame_inner1 ctx vars p q with
  | Result.Error () -> (p, [])
  | Result.Ok (model, p_prec, q_prec) ->
      compute_frame_inner2 ctx vars model p_prec q_prec
