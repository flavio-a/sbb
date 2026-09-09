open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Unifiers
open Match_uniform_transfer
open Option_utils
open Base
open Base.Option.Let_syntax

(** The piece of the premise [P] found to justify a goal [e ~ mu], as returned
    by {!find_matching_distr} and {!find_matching_distr_equality}. *)
type distr_match =
  | DMDist of typed_expr * distribution
      (** A plain [e1 ~ mu1] leaf of [P] justifying the goal: either a [Dist]
          leaf found directly in [P], or one implicitly derived (constant
          expression, change of variable via UNIF-TRANS, or a pair-split
          recombination) -- see {!find_matching_distr}. *)
  | DMConditioning of decorated_conditioning
      (** A [Conditioning] node of [P] whose list of expressions contains a
          match for the goal's expression. *)

type matches_function = typed_expr -> distribution -> distribution option
(** Parameters are E1 and µ1 respectively. Returns [Some µ1'] when [E1 ~ µ1] in
    P justifies the target E, where µ1' is the distribution E itself follows --
    which is µ1 for the rules that match E against E1 directly (syntactic
    equality, UNIF-TRANS), but not for every rule: a push-forward answers with
    the image of µ1 through the function relating the two. [None] when the
    premise leaf does not justify the target at all. *)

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
(* Constant expressions *)

type matcher_builder = require_injective:bool -> typed_expr -> matches_function
(** Builds the {!matches_function} for one *target* expression E.

    This is a builder rather than a plain {!matches_function} because the search
    doesn't always look for the caller's original E: when
    {!find_matching_distr_pair_split} decomposes a pair-typed E, each half is
    searched for with E replaced by [fst E]/[snd E]. Passing the builder down
    lets every recursion level rebuild the same matching policy (syntactic
    equality, UNIF-TRANS, ...) against its own target, instead of degrading to
    bare syntactic equality on the halves.

    [require_injective] is the other reason it is a builder: it is decided by
    the *premise* leaf being looked at, not by the target, so
    {!find_matching_distr_equality} instantiates the same builder twice, once
    per branch. A rule that only relates E and E1 ignores it; the ones that
    change the distribution need it, because a conditioning may only be pushed
    forward along an injective function. *)

type equality_matcher =
  make_matches:matcher_builder ->
  assertion ->
  typed_expr ->
  distribution ->
  (distr_match * assertion list * unifier list) option
(** The type of {!find_matching_distr_equality}, threaded into
    {!find_matching_distr_pair_split} as a parameter (rather than called by
    name) so the two functions don't need to be mutually recursive. *)

(** Fallback for {!find_matching_distr_equality}: when [e] is pair-typed and no
    single *-conjunct of [p0] matches the whole pair, tries to match [fst e] and
    [snd e] independently and recombine.

    Fires in two cases:
    - [mu = IndepProd (mu1, mu2)] is already ground: [mu] asserts independence
      of its two components by construction, so matching [fst e ~ mu1] and
      [snd e ~ mu2] separately is exactly as strong as matching [e ~ mu] whole.
    - [mu] is an unresolved existential variable: [fst e]/[snd e] are matched
      against two fresh existential distributions, and on success [mu] is
      instantiated to the [IndepProd] of whatever they matched.

    Deliberately NOT handled at all: a [Marginal] shape. Marginals of two
    coordinates of a correlated joint distribution aren't generally independent,
    so splitting a match for it into two independent sub-matches the way
    [IndepProd] allows would be unsound.

    This recursion is structurally decreasing on [e]'s type and thus terminating
    -- the split only fires when [e.tau] is [TPair (tau1, tau2)], and both
    sub-searches ({!find_both}) target expressions typed [tau1]/[tau2], strict
    subterms of it, so depth is bounded by the pair-nesting depth of [e.tau]. It
    is NOT decreasing on the expression itself: [fst q] is bigger than [q] when
    [q] isn't already a literal pair.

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
let find_matching_distr_pair_split
    ~(find_matching_distr_equality : equality_matcher)
    ~(make_matches : matcher_builder) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  let find_both (e1 : typed_expr) (mu1_target : distribution) (e2 : typed_expr)
      (mu2_target : distribution) :
      (distribution * distribution * assertion list * unifier list) option =
    let%bind dm1, rest1, u1 =
      find_matching_distr_equality ~make_matches p0 e1 mu1_target
    in
    let%bind mu1' =
      match dm1 with DMDist (_, mu1') -> Some mu1' | DMConditioning _ -> None
    in
    let%bind dm2, rest2, u2 =
      find_matching_distr_equality ~make_matches (Star rest1 |> aoat) e2
        mu2_target
    in
    let%bind mu2' =
      match dm2 with DMDist (_, mu2') -> Some mu2' | DMConditioning _ -> None
    in
    return (mu1', mu2', rest2, u1 @ u2)
  in
  let%bind tau1, tau2 = is_pair_type e.tau in
  match mu with
  | IndepProd (mu1, mu2) ->
      let proj (op : expr_un_op) (tau : basic_var_type) : typed_expr =
        { expr = Unop (op, e); tau } |> simplify_expr
      in
      let%bind mu1', mu2', rest, unifiers =
        find_both (proj First tau1) mu1 (proj Second tau2) mu2
      in
      return (DMDist (e, IndepProd (mu1', mu2')), rest, unifiers)
  | Id x when is_existential_variable x ->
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
  | _ -> None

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
    variable" in P between E and E1.

    [make_matches] is instantiated at [e] here, and threaded (not instantiated)
    into {!find_matching_distr_pair_split} so it can be re-instantiated at each
    projection. See {!matcher_builder}.

    Not exposed in the [.mli]: every external caller goes through
    {!find_matching_distr}, which also handles constant expressions and
    dependency-checks the resulting unifiers. *)
let rec find_matching_distr_equality ~(make_matches : matcher_builder)
    (p0 : assertion) (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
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
        (* A leaf of P is consumed whole, so a rule that answers with a
           distribution other than mu1 is fine here without further ado. *)
        let%bind mu1' = matches ~require_injective:false e1 mu1 in
        let%bind unifiers = unify_distrs mu1' mu in
        return (DMDist (e, mu1'), [], unifiers)
    | Conditioning { eta; v; exprs; p } ->
        (* First, look for an expression that matches E. A conditioning is not
           consumed but carried into C-CONS, so a rule that changes eta may
           only fire when it preserves the fibres: see [require_injective]. *)
        let%bind eta' =
          List.find_map exprs ~f:(fun e1 ->
              matches ~require_injective:true e1 eta)
        in
        (* If there is one, checks if mu and eta are unifiable *)
        let%bind unifiers = unify_distrs eta' mu in
        return (DMConditioning { eta; v; exprs; p }, [], unifiers)
    | Star ps ->
        (* Goes through ps and gets a match *)
        let res, ps' = find_map_and_rest ps ~f:go in
        let%bind p', ps'', unifiers = res in
        return (p', ps'' @ ps', unifiers)
  in
  first_some_thunk (go p0) (fun () ->
      find_matching_distr_pair_split ~find_matching_distr_equality ~make_matches
        p0 e mu)

(** See the [.mli] for documentation. *)
let find_matching_distr ?(restrict_to : assertion option) ~(push_forward : bool)
    ~(match_precise : bool) (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
  (* Printf.sprintf "looking for a match for %s ~ %s" (show_typed_expr e)
    (show_distribution mu)
  |> Stdlib.print_endline; *)
  (* A distribution can only justify a goal for an expression of its own output
     type. Every rule below preserves that by construction today, so this is a
     guard rather than a filter -- but the [exprs] of a conditioning mix
     arities (|x1 = fst v| contributes x1 alongside the whole v), so a rule
     that builds a distribution out of the target rather than reusing the
     premise's would otherwise be asked to produce an ill-typed one. *)
  let%bind () =
    Option.some_if (is_same_type (output_type_of_distribution mu) e.tau) ()
  in
  let constant_match =
    let%bind mu_e = constant_expr_distribution lambda e in
    let%bind unifiers = unify_distrs mu_e mu in
    return (DMDist (e, mu_e), [ p ], unifiers)
  in
  first_some_thunk constant_match (fun () ->
      (* Only the *search* is narrowed by [restrict_to]. The matchers keep
         closing over the whole premise, because what they use it for is
         UNIF-TRANS's determinism check, and a change of variable rewrites P
         rather than consuming from it -- the same asymmetry
         [find_matching_distr_pair_split] relies on. *)
      let searched = Option.value restrict_to ~default:p in
      let search ~(with_push_forward : bool) =
        find_matching_distr_equality
          ~make_matches:(fun ~require_injective target e1 mu1 ->
            if
              are_expr_equal e1 target
              || match_uniform_transform ~match_precise ctx lambda gamma p e1
                   mu1 target
            then Some mu1
            else if with_push_forward then
              Match_push_forward.push_forward ~require_injective ctx e1 mu1
                target
            else None)
          searched e mu
      in
      (* Two passes rather than one matcher that falls through, so that the
         push-forward is last across the *whole* premise and not just within
         one leaf. It matters because the search commits to the first leaf that
         matches: with a single pass, a push-forward against an early conjunct
         would beat an exact match against a later one, consuming a resource
         the proof still needs.

         The second pass re-runs the cheaper rules rather than only the
         push-forward, so that a pair-split whose halves need different rules
         still resolves. It therefore repeats UNIF-TRANS's invertibility
         queries, which are the expensive part of this search -- hence
         [first_some_thunk], which doesn't run it once the first pass has
         answered. *)
      first_some_thunk (search ~with_push_forward:false) (fun () ->
          if push_forward then search ~with_push_forward:true else None))
  >>= checks_all_unifiers_deps lambda
