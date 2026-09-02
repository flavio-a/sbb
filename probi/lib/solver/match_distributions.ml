open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Unifiers
open Match_uniform_transfer
open Base
open Base.Option.Let_syntax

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

type matcher_builder = typed_expr -> matches_function
(** Builds the {!matches_function} for one *target* expression E.

    This is a builder rather than a plain {!matches_function} because the search
    doesn't always look for the caller's original E: when
    {!find_matching_distr_pair_split} decomposes a pair-typed E, each half is
    searched for with E replaced by [fst E]/[snd E]. Passing the builder down
    lets every recursion level rebuild the same matching policy (syntactic
    equality, UNIF-TRANS, ...) against its own target, instead of degrading to
    bare syntactic equality on the halves. *)

(** Given expression [E] and distribution [µ], looks for a "matching assertion"
    in assertion [P0].

    - the simple [E ~ µ] matches.
    - a conditional [C µ -> v . |v = E|] matches.
    - if µ1 is uniform, [E1 ~ µ1] matches if there is an invertible function f
      such that E = f(E1).

    Returns a matching assertion, the rest of *-conjuncts in P and the
    unification needed.

    Note that, in the case of E = f(E1), the matching assertion is [E ~ µ] even
    though it doesn't appear in P. This is implicitly adding a "change of
    variable" in P between E and E1, that is sound when P is precise.

    [make_matches] is instantiated at [e] here, and threaded (not instantiated)
    into {!find_matching_distr_pair_split} so it can be re-instantiated at each
    projection. See {!matcher_builder}. *)
let rec find_matching_distr_equality ~(make_matches : matcher_builder)
    ~(evar_split_budget : int) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  let e = recompute_types e in
  let matches = make_matches e in
  let p0 = simplify_and_star p0 in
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
  Option.first_some (go p0)
    (find_matching_distr_pair_split ~make_matches ~evar_split_budget p0 e mu)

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

    The two sub-searches are threaded (the second searches only the leftover of
    the first) so the same *-conjunct of [p0] can't be consumed by both. Both
    halves must match a plain [Dist] leaf (not a [Conditioning]) -- there's no
    single sound [distr_match] to build out of a [Conditioning] half combined
    with anything else.

    Each half is searched with the caller's own matching policy, re-instantiated
    at that half's projection (see {!matcher_builder}) rather than at the outer
    [e] -- so UNIF-TRANS applies to the halves too. That matters in practice:
    matching [((r1, r0), ¬d) ~ U(32) ⊗ U(32) ⊗ Ber(0.5)] against a [P] owning
    [d ~ Ber(0.5)] needs UNIF-TRANS on the [snd] half alone, and without it the
    goal falls through to the SMT fallback, where encoding a precise goal at
    this scale does not terminate in reasonable time.

    Note the [matcher_builder] the caller supplies closes over the FULL premise,
    while the second half here searches only [rest1]. That asymmetry is
    intentional and sound: what the closed-over premise is used for is
    UNIF-TRANS's determinism check ([Match_uniform_transfer.check_determinism]),
    and a change of variable rewrites P rather than consuming from it -- so
    seeing a conjunct that the first half has already taken is not
    double-spending. Only the [p0] threading above, which is what actually
    consumes, needs to shrink. *)
and find_matching_distr_pair_split ~(make_matches : matcher_builder)
    ~(evar_split_budget : int) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  let find_both (e1 : typed_expr) (mu1_target : distribution) (e2 : typed_expr)
      (mu2_target : distribution) :
      (distribution * distribution * assertion list * unifier list) option =
    let%bind dm1, rest1, u1 =
      find_matching_distr_equality ~make_matches
        ~evar_split_budget:(evar_split_budget - 1) p0 e1 mu1_target
    in
    let%bind mu1' =
      match dm1 with DMDist (_, mu1') -> Some mu1' | DMConditioning _ -> None
    in
    let%bind dm2, rest2, u2 =
      find_matching_distr_equality ~make_matches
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

(** Looks for something that can play the role of [e ~ µ] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression (see {!constant_expr_distribution}): no
      search in [p] is needed, and nothing is consumed from it.
    + direct syntactic equality with some [e1 ~ µ1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ µ1] in [p] when [µ1] is uniform and
      [e] is an invertible function of [e1].
    + failing all of the above on a pair-typed [e], the pair-split fallback (see
      {!find_matching_distr_pair_split}), which retries the two halves
      separately with these same rules.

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
      -- in the constant-expression case, a [DMDist (e, µ_e)] is implicitly
      created in [p] as a sure-assertion and then via SURE-UNIT;
    - the rest of [p]'s *-conjuncts, ie. everything not used in the match;
    - the [unifier list] needed to instantiate existential variables so that the
      match holds. *)
let find_matching_distr ~(match_precise : bool) (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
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
        ~make_matches:(fun target e1 mu1 ->
          are_expr_equal e1 target
          || match_uniform_transform ~match_precise ctx lambda gamma p e1 mu1
               target)
        ~evar_split_budget:1 p e mu
      >>= checks_all_unifiers_deps lambda
