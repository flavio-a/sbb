open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Unifiers
open Uniform_transfer
open Option_utils
open Base
open Base.Option.Let_syntax

(** The piece of the premise [P] found to justify a goal [e ~ mu], as returned
    by {!find_matching_distr} and {!find_matching_distr_equality}. *)
type distr_match =
  | DMDist of typed_expr * distribution
      (** A plain [e1 ~ mu1] leaf of [P] justifying the goal: either a [Dist]
          leaf found directly in [P], or one implicitly derived (constant
          expression, or a change of variable via UNIF-TRANS) -- see
          {!find_matching_distr}. *)
  | DMConditioning of decorated_conditioning * typed_expr
      (** A [Conditioning] node [C eta -> v . body] of [P] whose body says what
          the goal's expression is, and how: the second component is [r], the
          expression over [v] (and deterministic variables) that the goal's
          expression is equal to inside [body] -- [Id v] when it is a partition
          expression, [v ⊕ c] when the body has [|e = v ⊕ c|]. C-CONS needs it
          to relate the goal's binder to [v]. *)

type distr_match_result = {
  matched : distr_match;  (** The piece of [P] that justifies the goal. *)
  frame : assertion list;
      (** The leftover *-conjuncts of [P], ie. everything not used in the match.
      *)
  unifiers : unifier list;
      (** The unifiers needed to instantiate existential variables so that the
          match holds. *)
}
(** What {!find_matching_distr} answers. *)

type matches_function = typed_expr -> distribution -> distribution option
(** Parameters are E1 and µ1 respectively. Returns [Some µ1'] when [E1 ~ µ1] in
    P justifies the target E, where µ1' is the distribution E itself follows --
    which is µ1 for the rules that match E against E1 directly (syntactic
    equality, UNIF-TRANS), but not for every rule: a push-forward answers with
    the image of µ1 through the function relating the two. [None] when the
    premise leaf does not justify the target at all. *)

type matcher_builder =
  require_injective:bool ->
  allow_own_var_change:bool ->
  typed_expr ->
  matches_function
(** Builds the {!matches_function} for one *target* expression E.

    A builder rather than a plain {!matches_function} because the two flags are
    decided by the *premise* leaf being looked at, not by the target, so
    {!find_matching_distr_equality} instantiates the same builder once per
    branch. Both restrict what a rule may do when the leaf is a conditioning,
    which is not consumed but carried into C-CONS, so the match must preserve
    its fibres:
    - [require_injective]: a rule that changes the distribution (the
      push-forward) may only do so along an injective function. A rule that only
      relates E and E1 ignores it.
    - [allow_own_var_change]: whether UNIF-TRANS may determinize the other
      variables of the function through OWN-VAR-CHANGE (see
      {!Uniform_transfer.check_determinism}). Off for a conditioning: C-CONS
      relates the binders as [w = r], which reads [r] as a function of [v] and
      constants only, so a merely owned -- still random -- variable in [r] would
      give [w] a different fibre than [v]. *)

(* ========================================================================== *)
(* Constant expressions *)

(** If [e] is a constant expression -- ie. its value is already fully determined
    by the quantifiers in [lambda], with no dependency on any resource in P --
    returns a distribution that [e] necessarily follows: a delta at [e]'s
    (possibly symbolic) value. Built by structural recursion on [e]:
    - a variable [x] that appears in [lambda] (ie. is quantified -- universal,
      existential or conditioning -- as opposed to a program variable) is
      [DeltaI x]
    - a value [v] is [DeltaV v]
    - a pair of constant expressions is the [IndepProd] of their distributions
    - a projection ([fst]/[snd]) of a constant expression is the corresponding
      [Marginal]
    - any other operation on constant operands is the push-forward of the
      product of the operands' distributions along the operation: a [Bind] whose
      body is the operation applied to the projections of the binder.

    The nested chain is simplified once at the end (see
    {!Ir.Distribution.simplify_distribution}).

    Only an expression mentioning a program variable, or a distribution, is not
    constant. *)
let constant_expr_distribution (lambda : quantified_identifier list)
    (e : typed_expr) : distribution option =
  let lambda_vars = of_list (List.map lambda ~f:to_identifier) in
  (* The push-forward of [operands] along [op], which rebuilds the expression
     from the operands' projections of the binder. Only the operation node keeps
     [e]'s type: the projections are typed off the binder, which is annotated
     with the product's own output type, as mk_bind wants it. *)
  let rec push_op (e : typed_expr) (operands : typed_expr list)
      (op : typed_expr list -> expr) : distribution option =
    let%bind mus = List.map operands ~f:go |> Option.all in
    (* The right-nested product of [mus]. *)
    let rec product (mus : distribution list) : distribution =
      match mus with
      | [ mu ] -> mu
      | mu :: mus -> IndepProd (mu, product mus)
      | [] -> invalid_arg "push_op: no operands"
    in
    let product = product mus in
    let x_name, x_expr = fresh_binder ~prefix:"#x_c" product in
    (* fst x, fst (snd x), ..., snd (... (snd x)): the right-nested leaves, one
       per operand. *)
    let rec projections (p : typed_expr) (n : int) : typed_expr list =
      if n <= 1 then [ p ]
      else proj First p :: projections (proj Second p) (n - 1)
    in
    let%bind body =
      pure_of_typed_expr
        { expr = op (projections x_expr (List.length operands)); tau = e.tau }
    in
    mk_bind x_name product body |> Result.ok
  and go (e : typed_expr) : distribution option =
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
    | Unop (Not, e1) ->
        push_op e [ e1 ] (function
          | [ p1 ] -> Unop (Not, p1)
          | _ -> assert false)
    | Binop
        ( (( Plus | Minus | Times | And | Or | Xor | Mod | Equal | NotEqual
           | LessOrEqual | LessThan | GreaterOrEqual | GreaterThan ) as op),
          e1,
          e2 ) ->
        push_op e [ e1; e2 ] (function
          | [ p1; p2 ] -> Binop (op, p1, p2)
          | _ -> assert false)
    | TernaryOp (eg, e1, e2) ->
        push_op e [ eg; e1; e2 ] (function
          | [ pg; p1; p2 ] -> TernaryOp (pg, p1, p2)
          | _ -> assert false)
    | DistributionEq _ | ProbOf _ -> None
  in
  go e |> Option.map ~f:simplify_distribution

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

(** The conditioning variable of [C eta -> v . _] as an expression, typed by
    what [eta] produces -- the same construction as [Solve_steps.c_unit_r]. *)
let conditioning_var_expr ({ eta; v; _ } : decorated_conditioning) : typed_expr
    =
  let tau_v = output_type_of_distribution eta in
  {
    expr =
      Id
        {
          id = v;
          idx = None;
          tau = { var_type = TBasic tau_v; qualifier = VarConditioning };
        };
    tau = tau_v;
  }

(** How the body of a conditioning [C eta -> v . body] says what the target [e]
    is, as expressions over [v]: for every sure equality [|e1 = r|] of [body]
    (either way round) with [v] free in [r] and [e1] a subexpression of [e], the
    reading [e[e1 := r]]. That is [r] itself when the equation is about [e], and
    [f(v)] when [e = f(e1)] and [e1] is a partition expression. Plus [v] when
    [e] is a partition expression only stated component-wise (a pair, see
    {!Ir.Assertions.partition_exprs}), which no single equation gives.

    Syntactic, so cheap: it is the filter that decides which candidates are
    worth an invertibility query. Both sides are simplified and retyped before
    being compared, as the target has been. *)
let readings_in_conditioning (cond : decorated_conditioning) (e : typed_expr) :
    typed_expr list =
  let v_expr = conditioning_var_expr cond in
  let norm (x : typed_expr) : typed_expr = recompute_types (simplify_expr x) in
  let e = norm e in
  let as_partition =
    if List.exists (partition_exprs cond) ~f:(are_expr_equal e) then [ v_expr ]
    else []
  in
  let by_equation =
    sure_equalities cond.p
    |> List.concat_map ~f:(fun (a, b) -> [ (a, b); (b, a) ])
    |> List.filter_map ~f:(fun (e1, r) ->
        if not (mem (fv_expr r) cond.v) then None
        else
          let e', replaced = replace_subexpressions [ (norm e1, r) ] e in
          Option.some_if replaced e')
  in
  List.fold (as_partition @ by_equation) ~init:[] ~f:(fun acc r ->
      if List.mem acc r ~equal:are_expr_equal then acc else r :: acc)
  |> List.rev

(** Given expression [E] and distribution [µ], looks for a "matching assertion"
    in assertion [P0].

    - the simple [E ~ µ] matches.
    - a conditional [C µ -> v . |v = E|] matches.
    - if µ1 is uniform, [E1 ~ µ1] matches if there is an invertible function f
      such that E = f(E1).
    - a conditional [C µ -> v . |E = r|] matches when [r], read as a function of
      [v], matches [v ~ µ] by the rules above (so [r = v ⊕ c] for a uniform [µ]
      through UNIF-TRANS, or an injective [r] through the push-forward).

    Returns a matching assertion, the rest of *-conjuncts in P and the
    unification needed.

    Note that, in the case of E = f(E1), the matching assertion is [E ~ µ] even
    though it doesn't appear in P. This is implicitly adding a "change of
    variable" in P between E and E1.

    [make_matches] is instantiated at [e] here, and, in a conditioning, at each
    reading [r] of [e] with [v] as the premise expression. See
    {!matcher_builder}. [allow_own_var_change] is what the builder gets against
    a [Dist] leaf; against a conditioning it is off regardless.

    Not exposed in the [.mli]: every external caller goes through
    {!find_matching_distr}, which also handles constant expressions and
    dependency-checks the resulting unifiers. *)
let find_matching_distr_equality ~(make_matches : matcher_builder)
    ~(allow_own_var_change : bool) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : distr_match_result option =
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
        let%bind mu1' =
          matches ~require_injective:false ~allow_own_var_change e1 mu1
        in
        let%bind unifiers = unify_distrs mu1' mu in
        return { matched = DMDist (e, mu1'); frame = []; unifiers }
    | Conditioning ({ eta; _ } as cond) ->
        (* The body tells what E is in terms of v; each such reading r is then
           matched against [v ~ eta] as a target of its own. A conditioning is
           not consumed but carried into C-CONS, which relates the binders as
           [w = r]: so a rule may only fire when it preserves the fibres, ie.
           when [r] is a function of [v] and quantified variables alone. See
           [require_injective] and [allow_own_var_change] in
           {!matcher_builder}. *)
        let v_expr = conditioning_var_expr cond in
        let%bind r, eta' =
          List.find_map (readings_in_conditioning cond e) ~f:(fun r ->
              make_matches ~require_injective:true ~allow_own_var_change:false r
                v_expr eta
              |> Option.map ~f:(fun eta' -> (r, eta')))
        in
        (* If there is one, checks if mu and eta are unifiable *)
        let%bind unifiers = unify_distrs eta' mu in
        return { matched = DMConditioning (cond, r); frame = []; unifiers }
    | Star ps ->
        (* Goes through ps and gets a match *)
        let res, ps' = find_map_and_rest ps ~f:go in
        let%bind { matched; frame = ps''; unifiers } = res in
        return { matched; frame = ps'' @ ps'; unifiers }
  in
  go p0

(** See the [.mli] for documentation. *)
let find_matching_distr ?(restrict_to : assertion option) ~(push_forward : bool)
    ~(allow_own_var_change : bool) (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e : typed_expr) (mu : distribution) :
    distr_match_result option =
  (* Printf.sprintf "looking for a match for %s ~ %s" (show_typed_expr e)
    (show_distribution mu)
  |> Stdlib.print_endline; *)
  (* A distribution can only justify a goal for an expression of its own output
     type. Every rule below preserves that by construction today, so this is a
     guard rather than a filter -- but the partition expressions of a
     conditioning mix arities (|x1 = fst v| contributes x1 alongside the whole
     v), so a rule that builds a distribution out of the target rather than
     reusing the premise's would otherwise be asked to produce an ill-typed
     one. *)
  let%bind () =
    Option.some_if (is_same_type (output_type_of_distribution mu) e.tau) ()
  in
  let constant_match =
    let%bind mu_e = constant_expr_distribution lambda e in
    let%bind unifiers = unify_distrs mu_e mu in
    return { matched = DMDist (e, mu_e); frame = [ p ]; unifiers }
  in
  (* Only the *search* is narrowed by [restrict_to]. The matchers keep
     closing over the whole premise, because what they use it for is
     UNIF-TRANS's determinism check, and a change of variable rewrites P
     rather than consuming from it. *)
  let search ~(with_push_forward : bool) =
    find_matching_distr_equality
      ~make_matches:(fun
          ~require_injective ~allow_own_var_change target e1 mu1 ->
        if
          are_expr_equal e1 target
          || match_uniform_transform ~allow_own_var_change ctx lambda gamma p e1
               mu1 target
        then Some mu1
        else if with_push_forward then
          Push_forward.push_forward ~require_injective ctx e1 mu1 target
        else None)
      ~allow_own_var_change
      (Option.value restrict_to ~default:p)
      e mu
  in
  let%bind result =
    find_first_some_thunk
      [
        (fun () -> constant_match);
        (* Two passes rather than one matcher that falls through, so that the
           push-forward is last across the *whole* premise and not just within
           one leaf. It matters because the search commits to the first leaf
           that matches: with a single pass, a push-forward against an early
           conjunct would beat an exact match against a later one, consuming a
           resource the proof still needs.

           The second pass re-runs the cheaper rules rather than only the
           push-forward, since the two are interleaved in one matcher. It
           therefore repeats UNIF-TRANS's invertibility queries, which are the
           expensive part of this search -- hence [find_first_some_thunk], which
           doesn't run it once the first pass has answered. *)
        (fun () -> search ~with_push_forward:false);
        (fun () ->
          if push_forward then search ~with_push_forward:true else None);
      ]
  in
  Option.some_if
    (List.for_all result.unifiers ~f:(checks_unifier_deps lambda))
    result
