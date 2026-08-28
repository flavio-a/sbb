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

let rec get_random_value (tau : basic_var_type) : encoded_value =
  match tau with
  | TBoolean -> Scalar (Smtml.Expr.Bool.v (Random.bool ()))
  | TIntegerBounded n ->
      Scalar (Smtml.Expr.value (Smtml.Value.Int (Z.of_int (Random.int n))))
  | TInteger ->
      Scalar
        (Smtml.Expr.value (Smtml.Value.Int (Z.of_int (Random.int 256 + 5321))))
  | TReal ->
      (* We expect floats to be probabilities in disguise *)
      Scalar (mk_real_of_float (Random.float_range 0.05 1.0))
  | TPair (tau1, tau2) -> Pair (get_random_value tau1, get_random_value tau2)

let get_random_distribution_probs (prob_vars : Smtml.Expr.t list) :
    Smtml.Expr.t list =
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
    (* Make them into SMT reals *)
    |> List.map ~f:mk_real_of_float
  in
  (* The last value is 1 - the others, so the sum is actually 1 *)
  let last =
    List.fold vals ~init:(mk_real_of_float 1.0) ~f:(fun acc e ->
        Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Sub acc e)
  in
  last :: vals

(** Assign a random value to each universal variable in vars. *)
let randomize_universal_vars (vars : variables_environment) : Smtml.Expr.t list
    =
  let assignments : Smtml.Expr.t list =
    List.filter_map vars ~f:(fun (x, tau) ->
        match tau with
        | { var_type = TBasic var_type; qualifier = VarUniversal } ->
            Some
              [
                equal_encoded
                  (mk_basic_const var_type x)
                  (get_random_value var_type);
              ]
        | { var_type = TDistribution var_type; qualifier = VarUniversal } ->
            let prob_vars, _ = universal_distribution_to_vars x var_type in
            let prob_vals = get_random_distribution_probs prob_vars in
            Some (List.map2_exn prob_vars prob_vals ~f:Smtml.Expr.Bool.equal)
        | _ -> None)
    |> List.concat
  in
  assignments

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
let le_random_universals (vars : variables_environment) (p1 : prob_space)
    (p2 : prob_space) : (Smtml.Model.t, le_random_failure) Result.t =
  (* Stdlib.print_endline "Starting randomized encoding..."; *)
  let accessors, state_vars = make_vars_accessors ~prefix:"_u_st_" vars in
  (* This first, "probe" solver is only used to search for a random
     assignment of the universal variables under which [p2] has a model; the
     real, full-timeout check below happens on a fresh solver. smtml solvers
     have no way to change parameters (eg. the timeout) after creation, unlike
     [Z3.Solver.set_parameters], so the two timeouts the old code applied to
     one persistent Z3 solver need two solver instances here instead. This is
     equivalent: [Solver.Batch] never permanently commits assertions into the
     underlying Z3 solver via `assert` -- it only ever replays its current
     assertion list to Z3 as `check`'s assumptions -- so re-adding the same
     constraints to a new solver reproduces exactly what reusing one Z3
     solver's persistent assertion stack did. *)
  let probe_params =
    Smtml.Params.(
      default ()
      $ (Timeout, (Local_config.get ()).frame_inference_timeout / 10)
      $ (Model, true))
  in
  let probe_solver = Z3Batch.create ~params:probe_params () in
  Z3Batch.add probe_solver [ p2.has_model_constraint accessors ];
  let%bind random_assignments =
    List.find_map
      (List.init 5 ~f:(Fn.const ()))
      ~f:(fun () ->
        (* Gets an assignment *)
        let random_assignments = randomize_universal_vars vars in
        Z3Batch.push probe_solver;
        (* Checks if the assignment validates has_model_p2 *)
        Z3Batch.add probe_solver random_assignments;
        match Z3Batch.check probe_solver [] with
        | `Unsat | `Unknown ->
            (* UNSAT or UNKNOWN: remove current assignment and retries *)
            Z3Batch.pop probe_solver 1;
            None
        | `Sat ->
            (* We found the assignment, we return it *)
            Some random_assignments)
    |> Result.of_option ~error:NotFound
  in
  let solver =
    Z3Batch.create
      ~params:
        Smtml.Params.(
          default ()
          $ (Timeout, (Local_config.get ()).frame_inference_timeout)
          $ (Model, true))
      ()
  in
  Z3Batch.add solver (p2.has_model_constraint accessors :: random_assignments);
  (* Checks if the assignment validates has_model_p1 *)
  Z3Batch.add solver
    [ p1.has_model_constraint accessors |> smt_simplify_bexpr_expr ];
  let%bind () =
    match Z3Batch.check solver [] with
    | `Unsat -> Result.fail NotEntails
    | `Unknown -> Result.fail Failure
    | `Sat -> Result.return ()
  in
  (* We add inclusion_map, indicator variables and probabilities_match. *)
  let inclusion_map = mk_smt_inclusion_map accessors state_vars p1 p2 in
  let indicators =
    inclusion_map.indicators
    |> List.map ~f:(fun (i2, is) ->
        ( i2,
          List.map is ~f:(fun (i1, e) ->
              let i_name = get_indicator_name i1 i2 in
              let i_var =
                Smtml.Expr.symbol
                  (Smtml.Symbol.make_const Smtml.Ty.Ty_bool i_name)
              in
              (i1, (i_var, Smtml.Expr.Bool.equal i_var e))) ))
  in
  let indicators_eqs =
    List.concat_map indicators ~f:(fun (_, is) ->
        List.map is ~f:(fun (_, (_, e)) -> smt_simplify_bexpr_expr e))
  in
  let probabilities_match = mk_probabilities_match inclusion_map in
  Z3Batch.add solver indicators_eqs;
  Z3Batch.add solver
    ([ inclusion_map.encoding; probabilities_match ]
    |> List.map ~f:smt_simplify_bexpr_expr);
  match Z3Batch.check solver [] with
  | `Unsat -> Result.fail NotEntails
  | `Unknown -> Result.fail Failure
  | `Sat -> Result.return (Z3Batch.model solver |> Option.value_exn)

type indicators_values = (int, (int, bool) List.Assoc.t) List.Assoc.t
(** Returns a list of evaluations of indicators. Parameters are the number of
    atoms in p1 and p2, respectively. Output is stored in a two-level
    associative list. The first level is the index of at2, the second the index
    of at1. *)

(** Returns a list of evaluations of indicators. Parameters are the number of
    atoms in p1 and p2, respectively. Output is stored in a two-level
    associative list. The first level is the index of at2, the second the index
    of at1. *)
let extract_indicators (model : Smtml.Model.t) (n1 : int) (n2 : int) :
    indicators_values =
  List.init n2 ~f:(fun i2 ->
      ( i2,
        List.init n1 ~f:(fun i1 ->
            let sym =
              Smtml.Symbol.make_const Smtml.Ty.Ty_bool
                (get_indicator_name i1 i2)
            in
            let v =
              match Smtml.Model.evaluate model sym with
              | Some Smtml.Value.True -> true
              | Some Smtml.Value.False | None -> false
              | Some _ -> failwith "Expected a boolean indicator value"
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

let compute_frame_inner1 (vars : variables_environment) (p : precise_assertion)
    (q : precise_assertion) :
    (Smtml.Model.t * precise_assertion * precise_assertion, unit) Result.t =
  let u_err r = Result.map_error ~f:(Fn.const ()) r in
  let%bind _ = Result.ok_if_true (List.is_empty p.conds) ~error:() in
  let p_pspace = probspace_of_precise_assertion vars p in
  let q_pspace = probspace_of_precise_assertion vars q in
  let%bind model = le_random_universals vars q_pspace p_pspace |> u_err in
  return (model, p, q)

let compute_frame_inner2 (vars : variables_environment) (model : Smtml.Model.t)
    (p : precise_assertion) (q : precise_assertion) :
    precise_assertion * precise_assertion_leaf list =
  let p_pspace_atoms = (probspace_of_precise_assertion vars p).atoms in
  let q_pspace_atoms = (probspace_of_precise_assertion vars q).atoms in
  let indicators_values =
    extract_indicators model (num_atoms q_pspace_atoms)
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
let compute_frame (vars : variables_environment) (p : precise_assertion)
    (q : precise_assertion) : precise_assertion * precise_assertion_leaf list =
  match compute_frame_inner1 vars p q with
  | Result.Error () -> (p, [])
  | Result.Ok (model, p_prec, q_prec) ->
      compute_frame_inner2 vars model p_prec q_prec
