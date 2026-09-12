(** Matching of a uniform distribution through a function, via rule C-TRANS.

    - TODO more docs and rationale here
    - TODO add rule OWN-VAR-CHANGE to the pdf *)

open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open Smtencoding.Invert_functions
open State_t
open Option_utils
open Base
open Base.Option.Let_syntax

(* Checks that mu1 is uniform, returns the output type *)
let rec check_mu_uniform (mu : distribution) : basic_var_type option =
  match mu with
  | BernoulliF 0.5 -> return TBoolean
  | BernoulliF _ -> None
  | BernoulliI _ -> None (* TODO approximation *)
  | Uniform n -> return (TIntegerBounded n)
  | DeltaV _ -> None (* TODO approximation *)
  | DeltaI _ -> None (* TODO approximation *)
  | IndepProd (mu1, mu2) ->
      (* The independent product is uniform iff both mu1 and mu2 are *)
      let%bind tau_1 = check_mu_uniform mu1 in
      let%bind tau_2 = check_mu_uniform mu2 in
      return (TPair (tau_1, tau_2))
  | Marginal (_mu, _idx_list) -> None (* TODO not supported yet *)
  | Bind (_, _, _) -> None (* TODO approximation *)
  | Id _ -> None (* TODO approximation *)

(** Checks if [E] is owned in [P]. Simplified search.

    Internally, this implements a simplified search for a matching distribution
    for [E ~ _]. See {!match_distribution.find_matching_distr_equality} for the
    full thing. This is a simplified version, because
    - (1) it doesn't compute a match, only the existence; and
    - (2) it doesn't pull all the tricks, but only attempts basic matching.

    - the simple [E ~ µ] matches
    - a conditional [C µ -> v . |v = E|] matches: deliberately only the aliases
      of [v] ({!Ir.Assertions.partition_exprs}), not the other equations of the
      body -- this is the light-weight check [check_determinism] runs. *)
let find_ownership (p0 : assertion) (e : typed_expr) : unit option =
  let e = recompute_types e in
  let p0 = simplify_and_star p0 in
  let matches = are_expr_equal e in
  let rec go (p : assertion) =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> None
    | And _ -> None
    | Exist (_, _, _) -> None
    | Dist (e1, _mu1) -> Option.some_if (matches (recompute_types e1)) ()
    | Conditioning cond ->
        (* Look for a partition expression that matches E *)
        let%bind _ = List.find (partition_exprs cond) ~f:matches in
        return ()
    | Star ps -> List.find_map ~f:go ps (* Find if there's any match *)
  in
  go p0

(** Check if P entails "determinization" of all variables in y_vex.

    A variable [y] is determinizable in P if
    - [y] is already deterministic (ie. quantified)
    - P entails ownership of [y], when [allow_own_var_change] is set

    The second condition is based on rule OWN-VAR-CHANGE, that allows to perform
    a change of variable in P. It is up to the caller to say whether the rule is
    applicable: it is sound when the thing to match is precise, and not when the
    match is carried into C-CONS (see
    {!Match_distributions.find_matching_distr_equality}).

    Note this check is NON-CONSUMING: a change of variable rewrites P, it does
    not spend any of its resources. So [p] here may (and should) be the whole
    premise, even when the caller is midway through a search that has already
    earmarked some *-conjuncts of it for something else -- finding [y] owned in
    a conjunct another part of the match will consume is not double-spending.
    See [Match_distributions.find_matching_distr_pair_split], which relies on
    this when matching the two halves of a pair.

    Corner cut: currently the check if [y] is owned in P is very light, it
    doesn't use the full matching facility. This is to keep recursion at bay. *)
let check_determinism ~(allow_own_var_change : bool)
    (lambda : quantified_identifier list) (p : assertion)
    (y_vex : annotated_identifier list) : unit option =
  let lambda_vars = List.map lambda ~f:to_identifier in
  (* y is quantified *)
  let is_quantified y =
    Option.some_if (List.mem ~equal:equal_identifier lambda_vars y.id) ()
  in
  (* P entails ownership of y *)
  let is_owned_in_p (y : annotated_identifier) =
    let y_expr : typed_expr =
      { expr = Id y; tau = get_basic_type y.tau.var_type |> Option.value_exn }
    in
    find_ownership p y_expr
  in
  (* OWN-VAR-CHANGE, only when the caller allows it *)
  let is_owned =
    if allow_own_var_change then is_owned_in_p else Fn.const None
  in
  let is_deterministic y =
    first_some_thunk (is_quantified y) (fun () -> is_owned y)
  in
  List.map y_vex ~f:is_deterministic |> Option.all_unit

(** Uses SMT solver to check if [e1], as a function of [x], is invertible.

    [y_vec] are the free variables of [e1] other than [x] *)
let check_f_inv (ctx : Z3.context) (e1 : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : unit option
    =
  Option.some_if (is_invertible ctx e1 y_vec x) ()

(** Matches [e1 ~ µ] through C-TRANS, that is, it tries to apply an invertible
    function to [e2] to match [e1] when [µ] is uniform.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)]

    [allow_own_var_change] says whether the other variables of [f] may be
    determinized through OWN-VAR-CHANGE, or must already be quantified: see
    {!check_determinism}. *)
let match_uniform_transform_option ~(ctx : Z3.context)
    ~(allow_own_var_change : bool) (lambda : quantified_identifier list)
    (p : assertion) (e1 : typed_expr) (mu : distribution) (e2 : typed_expr) :
    unit option =
  (* mu1 must be uniform *)
  let%bind tau_mu1 = check_mu_uniform mu in
  (* Printf.sprintf "match_unif_transform %s ~ %s \n %s" (show_typed_expr e1)
    (show_distribution mu) (show_typed_expr e2)
  |> Stdlib.print_endline; *)
  (* e1 and e2 must have the same type *)
  let%bind () = Option.some_if (is_same_type e1.tau e2.tau) () in
  (* e1 must appear as a subexpression of e2 *)
  let fv_e2 = fv_expr e2 in
  let e1_prefix = "#x_inv" in
  (* The name only has to avoid capturing something already free in e2. *)
  let e1_name =
    if mem fv_e2 e1_prefix then fresh_name ~prefix:e1_prefix fv_e2
    else e1_prefix
  in
  let e1_var =
    {
      id = e1_name;
      idx = None;
      tau = { var_type = TBasic tau_mu1; qualifier = VarUniversal };
    }
  in
  let%bind e2' = replace_subexpression e1 e1_var e2 in
  (* Printf.sprintf "identified %s" (show_typed_expr e2') |> Stdlib.print_endline; *)
  (* The Y vector is made of all free variables in e2' except e1_name *)
  let y_vec =
    fv_annotated_expr e2'
    |> List.filter ~f:(fun y -> not (equal_identifier e1_name y.id))
  in
  (* P entails "determinization" of all variables in y_vec *)
  let%bind () = check_determinism ~allow_own_var_change lambda p y_vec in
  (* e2' defines a function invertible in e1_name, for every value of y_vec *)
  let%bind () = check_f_inv ctx e2' y_vec e1_var in
  (* Printf.sprintf "matched!" |> Stdlib.print_endline; *)
  return ()

(** Boolean wrapper of {!match_uniform_transform_option} *)
let match_uniform_transform ~(allow_own_var_change : bool) (ctx : Z3.context)
    (lambda : quantified_identifier list) (_gamma : typed_expr list)
    (p : assertion) (e1 : typed_expr) (mu : distribution) (e2 : typed_expr) :
    bool =
  match_uniform_transform_option ~ctx ~allow_own_var_change lambda p e1 mu e2
  |> Option.is_some
