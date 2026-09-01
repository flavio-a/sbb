open Ir.Types
open Ir.Program_states
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open Smtencoding.Invert_functions
open Unifiers
open State_t
open Base
open Base.Option.Let_syntax

(* ========================================================================== *)
(* Unifiers *)

(** Unify mu2 into mu1 under the assumption that mu1 has no evars.

    Return a list of unifiers. A unifier is a substitution for an evar.

    There's a bunch of approximations, made because they are currently hard to
    encode. For instance:
    - if mu2 is not a variable and mu1 is a variable, they never unify (this is
      actually possible but currently hard to encode)
    - if mu2 is a universal/conditioning variable, only unify with something
      directly equal (again, hard to encode) *)
let unify_distrs (mu1 : distribution) (mu2 : distribution) : unifier list option
    =
  if not (List.is_empty (get_distr_evars mu1)) then
    failwith "shouldn't call unify_distrs with a mu1 containing evars"
  else
    let rec go (mu1 : distribution) mu2 : unifier list option =
      match mu2 with
      | BernoulliF p2 -> (
          match mu1 with
          | BernoulliF p1 -> Option.some_if (Float.equal p1 p2) []
          | DeltaV (BooleanV b) ->
              Option.some_if (Float.equal p2 (if b then 1.0 else 0.0)) []
          | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _
          | Marginal _ | Id _ ->
              None)
      | BernoulliI x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | BernoulliF p1 -> [ UEBasicV (x2, RealV p1) ] |> return
            | BernoulliI x1 -> [ UEBasicI (x2, x1) ] |> return
            | DeltaV (BooleanV b) ->
                [ UEBasicV (x2, RealV (if b then 1.0 else 0.0)) ] |> return
            | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _ | Marginal _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | BernoulliI x1 ->
                Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Id _ ->
                None)
      | Uniform n2 -> (
          match mu1 with
          | Uniform n1 -> Option.some_if (Int.equal n1 n2) []
          | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
          | Marginal _ ->
              None
          | Id _ -> None)
      | DeltaV v2 -> (
          match mu1 with
          | BernoulliF p1 -> (
              match v2 with
              | BooleanV b ->
                  Option.some_if (Float.equal p1 (if b then 1.0 else 0.0)) []
              | IntegerV _ | RealV _ | PairV (_, _) -> None)
          | DeltaV v1 -> Option.some_if (equal_value v1 v2) []
          | DeltaI _ (* TODO *) | Uniform _ (* TODO *) | IndepProd _ (* TODO *)
          | BernoulliI _ | Marginal _ | Id _ ->
              None)
      | DeltaI x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | DeltaV v -> [ UEBasicV (x2, v) ] |> return
            | DeltaI x1 -> [ UEBasicI (x2, x1) ] |> return
            | BernoulliF _ | BernoulliI _ -> None (* TODO *)
            | Uniform _ | IndepProd _ | Marginal _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | DeltaI x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | IndepProd _
            | Marginal _ | Id _ ->
                None)
      | IndepProd (mu21, mu22) -> (
          match mu1 with
          | IndepProd (mu11, mu12) ->
              let%bind u1 = go mu11 mu21 in
              let%bind u2 = go mu12 mu22 in
              return (List.unordered_append u1 u2)
          | _ -> None)
      | Marginal (mu2', idx_list) -> (
          match mu1 with
          | Marginal (mu1', idx_list1) ->
              let%bind () =
                Option.some_if (List.equal equal_int idx_list idx_list1) ()
              in
              go mu1' mu2'
          | DeltaV _ (* TODO *) | DeltaI _ (* TODO *) | Id _ -> None
          | BernoulliF _ | BernoulliI _ | Uniform _ | IndepProd _ -> None)
      | Id x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            return [ UEDistr (x2, mu1) ]
          else
            (* Else it still matches itself *)
            match mu1 with
            | Id x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Uniform _ ->
                None)
    in
    go mu1 mu2

(** Check that a unifier doesn't depend on variables defined below the
    existential variable it's unifying. *)
let checks_unifier_deps (lambda : quantified_identifier list) (u : unifier) :
    bool =
  let u_id, u_deps =
    match u with
    | UEDistr (id, mu) -> (id.id, fv_distribution mu)
    | UEBasicV (id, _) -> (id.id, empty)
    | UEBasicI (id, id') -> (id.id, singleton id'.id)
  in
  lambda |> List.map ~f:to_identifier
  (* Variables defined below u_id in lambda *)
  |> List.drop_while ~f:(Fn.non (equal_identifier u_id))
  (* None them is in the dependencies of u *)
  |> List.for_all ~f:(Fn.non (mem u_deps))

let checks_all_unifiers_deps (lambda : quantified_identifier list)
    (v : 'a * 'b * unifier list) : ('a * 'b * unifier list) option =
  let _, _, unifiers = v in
  Option.some_if (List.for_all unifiers ~f:(checks_unifier_deps lambda)) v

(* ========================================================================== *)
(* Constant expressions *)

(** If [e] is a constant expression -- ie. its value is already fully determined
    by the quantifiers in [lambda], with no dependency on any resource in P --
    returns a distribution that [e] necessarily follows: a delta at [e]'s
    (possibly symbolic) value.

    This is deliberately limited to what the [distribution] type can currently
    express, so it only recognizes:
    - a variable [x] that appears in [lambda] (ie. is quantified -- universal,
      existential or conditioning -- as opposed to a program variable), matched
      by [DeltaI x]
    - a value [v], matched by [DeltaV v]
    - a pair of constant expressions, matched by the [IndepProd] of their
      distributions
    - a projection ([fst]/[snd]) of a constant expression, matched by the
      corresponding [Marginal]

    Anything else returns [None], even if it happens to be constant (eg. an
    arithmetic expression over quantified variables) -- this can be improved
    later. *)
let constant_expr_distribution (lambda : quantified_identifier list)
    (e : typed_expr) : distribution option =
  let lambda_vars = of_list (List.map lambda ~f:to_identifier) in
  let rec go (e : typed_expr) : distribution option =
    match e.expr with
    | Id x -> if mem lambda_vars x.id then Some (DeltaI x) else None
    | ValI _ | ValB _ | ValR _ ->
        value_of_typed_expr e |> Option.map ~f:(fun v -> DeltaV v)
    | Binop (Comma, e1, e2) ->
        let%bind mu1 = go e1 in
        let%bind mu2 = go e2 in
        Some (IndepProd (mu1, mu2))
    | Unop (First, e') ->
        let%bind mu' = go e' in
        let k1 =
          List.length
            (flatten_pair_types (first_type e'.tau |> Option.value_exn))
        in
        Some (Marginal (mu', List.init k1 ~f:Fn.id))
    | Unop (Second, e') ->
        let%bind mu' = go e' in
        let k1 =
          List.length
            (flatten_pair_types (first_type e'.tau |> Option.value_exn))
        in
        let k2 =
          List.length
            (flatten_pair_types (second_type e'.tau |> Option.value_exn))
        in
        Some (Marginal (mu', List.init k2 ~f:(( + ) k1)))
    | Unop (Not, _)
    | Binop
        ( ( Plus | Minus | Times | And | Or | Xor | Mod | Equal | NotEqual
          | LessOrEqual | LessThan | GreaterOrEqual | GreaterThan ),
          _,
          _ )
    | TernaryOp _ | DistributionEq _ | ProbOf _ ->
        None
  in
  go e

(* ========================================================================== *)
(* find_match_distr, parametric on the matching of expressions *)

(* Returns an evaluation of f that returns Some, and returns None if there is no
   such element. Also returns the rest of the list. *)
let find_map_and_rest ~(f : 'a -> 'b option) : 'a list -> 'b option * 'a list =
  let rec go (acc : 'a list) (xs : 'a list) =
    match xs with
    | [] -> (None, List.rev acc)
    | x :: xs -> (
        match f x with
        | None -> go (x :: acc) xs
        | Some v -> (Some v, List.rev_append acc xs))
  in
  go []

type distr_match =
  | DMDist of typed_expr * distribution
  | DMConditioning of decorated_conditioning

type matches_function = typed_expr -> distribution -> bool
(** Parameters are E1 and µ1 respectively. It must return true if [E1 ~ µ1] in P
    matches [E ~ µ] in Q *)

(** Decides whether two expressions e1 and e2 are equal. *)
let rec are_expr_equal (e1 : typed_expr) (e2 : typed_expr) : bool =
  (* Syntactic equality *)
  (* TODO implementation can be improved *)
  equal_typed_expr e1 e2
  ||
  (* Pair equality *)
  match e1.tau with
  | TPair (tau1, tau2) ->
      let proj (op : expr_un_op) (tau : basic_var_type) (e : typed_expr) :
          typed_expr =
        { expr = Unop (op, e); tau } |> simplify_expr
      in
      are_expr_equal (proj First tau1 e1) (proj First tau1 e2)
      && are_expr_equal (proj Second tau2 e1) (proj Second tau2 e2)
  | TBoolean | TIntegerBounded _ | TInteger | TReal -> false

(** Given expression E and distribution µ, looks for a matching [E ~ µ] in
    assertion P0.

    - the simple [E ~ µ] matches.
    - a conditional [C µ -> v . |v = E|] matches.
    - if µ1 is uniform, [E1 ~ µ1] matches if there is an invertible function f
      such that E = f(E1).

    Returns a matching assertion, the rest of *-conjuncts in P and the
    unification needed.

    Note that, in the case of E = f(E1), the matching assertion is [E ~ µ] even
    though it doesn't appear in P. This is implicitly adding a "change of
    variable" in P between E and E1, that is sound when P is precise. *)
let rec find_matching_distr_equality ~(matches : matches_function)
    ~(evar_split_budget : int) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  let e = recompute_types e in
  let rec go (p : assertion) =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> None
    | And _ -> None
    | Exist (_, _, _) -> None
    | Dist (e1, mu1) ->
        let e1 = recompute_types e1 in
        let%bind () = Option.some_if (matches e1 mu1) () in
        let%bind unifiers = unify_distrs mu1 mu in
        return (DMDist (e, mu1), [], unifiers)
    | Conditioning { eta; v; exprs; p } ->
        (* First, look for an expression that matches E *)
        (* TODO add match_unif_transform here too? *)
        let%bind _ = List.find exprs ~f:(fun e1 -> matches e1 eta) in
        (* If there is one, checks if mu and eta are unifiable *)
        let%bind unifiers = unify_distrs eta mu in
        return (DMConditioning { eta; v; exprs; p }, [], unifiers)
    | Star ps ->
        (* Goes through ps and gets a match *)
        let res, ps' = find_map_and_rest ps ~f:go in
        let%bind p', ps'', unifiers = res in
        return (p', ps'' @ ps', unifiers)
  in
  Option.first_some
    (go (simplify_and_star p0))
    (find_matching_distr_pair_split ~evar_split_budget p0 e mu)

(** Fallback for {!find_matching_distr_equality}: when [e] is pair-typed and no
    single *-conjunct of [p0] matches the whole pair, tries to match [fst e] and
    [snd e] independently and recombine.

    Fires in two cases:
    - [mu = IndepProd (mu1, mu2)] is already ground: [mu] asserts independence
      of its two components by construction, so matching [fst e ~ mu1] and
      [snd e ~ mu2] separately is exactly as strong as matching [e ~ mu] whole.
    - [mu] is an unresolved existential variable, and [evar_split_budget > 0]:
      [fst e]/[snd e] are matched against two fresh existential distributions,
      and on success [mu] is instantiated to the [IndepProd] of whatever they
      matched (see [evar_split_budget] below for why this is gated).

    Deliberately NOT handled at all: a [Marginal] shape. Marginals of two
    coordinates of a correlated joint distribution aren't generally independent,
    so splitting a match for it into two independent sub-matches the way
    [IndepProd] allows would be unsound.

    [evar_split_budget] guards the existential-[mu] case specifically. It was
    tried unconditionally once and caused [test-inputs/ot-indep-fixed] to hang:
    resolving [mu := IndepProd (mu1', mu2')] applies that unifier everywhere,
    which can recreate a shape the existing "merge [x1 ~ mu1 ∧ x2 ~ mu2] into
    [(x1, x2) ~ mu12]" normalizing step (`merge_and_dist`) merges again under a
    freshly-derived name, oscillating with the very step that produced [mu] in
    the first place -- and [solver_search.go] has no fuel counter or
    progress-must-shrink check to catch that, so each round's (non-free) cost
    (C-UNIT-R/C-FRAME/C-CONS, potentially newly exposing small-domain
    conditionings to instantiation) compounds. This is bounded, not eliminated,
    by depth-limiting: every recursive call made from inside this function's own
    [find_both] passes [~evar_split_budget:(evar_split_budget - 1)], so a chain
    of nested pair-splits can resolve at most [evar_split_budget] bare
    existentials before refusing further ones. Ground [IndepProd] nesting itself
    stays unbounded (it's structurally decreasing and evar-free, so it was never
    the risk) -- only entering the existential-[mu] branch spends budget.

    Both call sites of {!find_matching_distr_equality} outside this module's own
    recursion currently pass [~evar_split_budget:1] -- NOT because depth 1 is
    known to be exactly the right amount (it isn't: a doubly-nested existential
    pair, needing depth 2, shows up for real in
    [test-inputs/temp/ot-indep-fixed-half-1-1] and depth 1 doesn't solve it) but
    because depth 2 was empirically tried and found unsafe: it's not really
    about the {i intended} recursion in this function at all, but about a
    SEPARATE top-level entry point -- [match_unif_transform_check_determinism]
    below calls {!find_matching_distr_equality} fresh (with a full budget again)
    for every candidate UNIF-TRANS y_vec check, and at depth 2 each of those
    fresh searches got expensive enough (recursing one level into pair-split
    itself) that many of them together reproduced the same kind of hang, even
    though the immediate repro problem ([ot-indep-fixed-half-1-1]) is much
    smaller than the original ([ot-indep-fixed]) hang. So depth 1 is the largest
    value confirmed empirically safe here, not a value chosen for its own sake
    -- this is a real, un-eliminated limitation, not just an unproven residual
    risk.

    The two sub-searches are threaded (the second searches only the leftover of
    the first) so the same *-conjunct of [p0] can't be consumed by both. Both
    halves must match a plain [Dist] leaf (not a [Conditioning]) -- there's no
    single sound [distr_match] to build out of a [Conditioning] half combined
    with anything else.

    Note this deliberately doesn't reuse the caller's [matches] predicate --
    that one is built to test candidates against the whole (outer) [e], not
    against [fst e]/[snd e], so it would never fire correctly here. Instead each
    half is matched by plain {!are_expr_equal} against its own projection; in
    particular this means UNIF-TRANS isn't tried for either half (there's no
    [ctx]/[lambda]/[gamma] available at this layer to do so). *)
and find_matching_distr_pair_split ~(evar_split_budget : int) (p0 : assertion)
    (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
  let find_both (e1 : typed_expr) (mu1_target : distribution) (e2 : typed_expr)
      (mu2_target : distribution) :
      (distribution * distribution * assertion list * unifier list) option =
    let%bind dm1, rest1, u1 =
      find_matching_distr_equality
        ~matches:(fun e1' _ -> are_expr_equal e1' e1)
        ~evar_split_budget:(evar_split_budget - 1) p0 e1 mu1_target
    in
    let%bind mu1' =
      match dm1 with DMDist (_, mu1') -> Some mu1' | DMConditioning _ -> None
    in
    let%bind dm2, rest2, u2 =
      find_matching_distr_equality
        ~matches:(fun e2' _ -> are_expr_equal e2' e2)
        ~evar_split_budget:(evar_split_budget - 1) (Star rest1 |> aoat) e2
        mu2_target
    in
    let%bind mu2' =
      match dm2 with DMDist (_, mu2') -> Some mu2' | DMConditioning _ -> None
    in
    return (mu1', mu2', rest2, u1 @ u2)
  in
  match (e.tau, mu) with
  | TPair (tau1, tau2), IndepProd (mu1, mu2) ->
      let proj (op : expr_un_op) (tau : basic_var_type) : typed_expr =
        { expr = Unop (op, e); tau } |> simplify_expr
      in
      let%bind mu1', mu2', rest, unifiers =
        find_both (proj First tau1) mu1 (proj Second tau2) mu2
      in
      return (DMDist (e, IndepProd (mu1', mu2')), rest, unifiers)
  | TPair (tau1, tau2), Id x
    when evar_split_budget > 0 && is_existential_variable x.tau ->
      let proj (op : expr_un_op) (tau : basic_var_type) : typed_expr =
        { expr = Unop (op, e); tau } |> simplify_expr
      in
      let fresh_mu_var (tau : basic_var_type) : identifier * distribution =
        let id = fresh_name ~prefix:"!mu_pair" (fv_distribution mu) in
        ( id,
          Id
            {
              id;
              idx = None;
              tau = { var_type = TDistribution tau; qualifier = VarExistential };
            } )
      in
      let id1, mu1_var = fresh_mu_var tau1 in
      let id2, mu2_var = fresh_mu_var tau2 in
      let%bind mu1', mu2', rest, unifiers =
        find_both (proj First tau1) mu1_var (proj Second tau2) mu2_var
      in
      (* [id1]/[id2] are purely internal search targets, never referenced
         anywhere outside this branch -- drop their (no-op) bindings rather
         than leak them into the solver's unifier list. *)
      let unifiers =
        List.filter unifiers ~f:(fun u ->
            let id = evar_of_unifier u in
            (not (equal_identifier id id1)) && not (equal_identifier id id2))
      in
      return
        ( DMDist (e, IndepProd (mu1', mu2')),
          rest,
          UEDistr (x, IndepProd (mu1', mu2')) :: unifiers )
  | ( (TBoolean | TIntegerBounded _ | TInteger | TReal),
      ( BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
      | Marginal _ | Id _ | IndepProd _ ) )
  | ( TPair _,
      ( BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
      | Marginal _ ) )
  | TPair _, Id _ ->
      None

(* ========================================================================== *)

(* Checks that mu1 is uniform, returns the output type *)
let rec match_unif_transform_check_mu (mu : distribution) :
    basic_var_type option =
  match mu with
  | BernoulliF 0.5 -> return TBoolean
  | BernoulliF _ -> None
  | BernoulliI _ -> None (* TODO approximation *)
  | Uniform n -> return (TIntegerBounded n)
  | DeltaV _ -> None (* TODO approximation *)
  | DeltaI _ -> None (* TODO approximation *)
  | IndepProd (mu1, mu2) ->
      (* The independent product is uniform iff both mu1 and mu2 are *)
      let%bind tau_1 = match_unif_transform_check_mu mu1 in
      let%bind tau_2 = match_unif_transform_check_mu mu2 in
      return (TPair (tau_1, tau_2))
  | Marginal (_mu, _idx_list) -> None (* Not supported yet *)
  | Id _ -> None (* TODO approximation *)

(** Check if P entails "determinization" of all variables in y_vex.

    P entails determinization of variable [[y]] if
    - [[y]] is already deterministic (ie. quantified)
    - P is precise and entails ownership of [[y]] *)
let match_unif_transform_check_determinism (lambda : quantified_identifier list)
    (_gamma : typed_expr list) (p : assertion)
    (y_vex : annotated_identifier list) : unit option =
  let lambda_vars = List.map lambda ~f:to_identifier in
  let is_quantified x = List.mem ~equal:equal_identifier lambda_vars x.id in
  let match_own_in_p (x : annotated_identifier) : bool =
    let tau_x = get_basic_type x.tau.var_type |> Option.value_exn in
    let mux_name =
      fresh_name ~prefix:"!mux" (union (of_list lambda_vars) (fv p))
    in
    let mux : distribution =
      Id
        {
          id = mux_name;
          idx = None;
          tau = { var_type = TDistribution tau_x; qualifier = VarExistential };
        }
    in
    let x : typed_expr = { expr = Id x; tau = tau_x } in
    find_matching_distr_equality
      ~matches:(fun e1 _ -> are_expr_equal x e1)
      ~evar_split_budget:1 p x mux
    |> Option.is_some
  in
  let is_deterministic =
    if p.precise then fun x -> is_quantified x || match_own_in_p x
    else fun x -> is_quantified x
  in
  List.for_all y_vex ~f:is_deterministic |> Fn.flip Option.some_if ()

(* Doesn't get y_vec because it also needs types of variables, so it extracts them directly from e1' *)
let match_unif_transform_check_f_inv (ctx : Z3.context) (e1' : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : unit option
    =
  Option.some_if (is_invertible ctx e1' y_vec x) ()

(** Matches expressions through UNIF-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)] *)
let match_unif_transform (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e1 : typed_expr) (mu1 : distribution) (e2 : typed_expr) :
    bool =
  ((* mu1 must be uniform *)
   let%bind tau_mu1 = match_unif_transform_check_mu mu1 in
   (* Printf.sprintf "match_unif_transform %s ~ %s \n %s" (show_typed_expr e1)
     (show_distribution mu1) (show_typed_expr e2)
   |> Stdlib.print_endline; *)
   (* e1 and e2 must have the same type *)
   let%bind () = Option.some_if (is_same_type e1.tau e2.tau) () in
   (* e1 must appear as a subexpression of e2 *)
   let fv_e2 = fv_expr e2 in
   let e1_prefix = "#x_inv" in
   let e1_name =
     if mem fv_e2 e1_prefix then e1_prefix
     else fresh_name ~prefix:e1_prefix fv_e2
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
   (* P entails ownership of all variables in y_vec *)
   let%bind () = match_unif_transform_check_determinism lambda gamma p y_vec in
   (* e2' defines a function invertible in e1_name, for every value of y_vec *)
   let%bind () = match_unif_transform_check_f_inv ctx e2' y_vec e1_var in
   (* Printf.sprintf "matched!" |> Stdlib.print_endline; *)
   return ())
  |> Option.is_some

(* ========================================================================== *)
(* Interface *)

(** Looks for something that can play the role of [e ~ mu] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression (see {!constant_expr_distribution}): no
      search in [p] is needed, and nothing is consumed from it.
    + direct syntactic equality with some [e1 ~ mu1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ mu1] in [p] when [mu1] is uniform
      and [e] is an invertible function of [e1].

    Arguments:
    - [ctx] is the Z3 context, needed by UNIF-TRANS to check invertibility.
    - [lambda] is Λ, the goal's list of quantified identifiers (order matters);
      used both to recognize constant expressions and to reject unifiers that
      would depend on a variable quantified after the existential they
      instantiate.
    - [gamma] is Γ, the pure/sure context, used by UNIF-TRANS to check that the
      variables an invertible function depends on are already determined.
    - [p] is the premise P to search.
    - [e] and [mu] are the expression and distribution from the goal [e ~ mu].

    Returns [None] if no match is found, or if every candidate's unifiers fail
    the [lambda]-dependency check. Otherwise, returns:
    - the matching piece of [p], either a [Dist] leaf or a [Conditioning] whose
      list of expressions contains a match for [e] (wrapped as a [distr_match])
      -- in the constant-expression case, a [DMDist (e, mu_e)] is implicitly
      created in [p] as a sure-assertion and then via SURE-UNIT;
    - the rest of [p]'s *-conjuncts, ie. everything not used in the match;
    - the [unifier list] needed to instantiate existential variables so that the
      match holds. *)
let find_matching_distr (ctx : Z3.context) (lambda : quantified_identifier list)
    (gamma : typed_expr list) (p : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  (* Printf.sprintf "looking for a match for %s ~ %s" (show_typed_expr e)
    (show_distribution mu)
  |> Stdlib.print_endline; *)
  let constant_match =
    let%bind mu_e = constant_expr_distribution lambda e in
    let%bind unifiers = unify_distrs mu_e mu in
    checks_all_unifiers_deps lambda (DMDist (e, mu_e), [ p ], unifiers)
  in
  match constant_match with
  | Some _ -> constant_match
  | None ->
      find_matching_distr_equality
        ~matches:(fun e1 mu1 ->
          are_expr_equal e1 e
          || match_unif_transform ctx lambda gamma p e1 mu1 e)
        ~evar_split_budget:1 p e mu
      >>= checks_all_unifiers_deps lambda
