(** Syntactic transformations of assertions that preserve the semantics *)

open Types
open Distribution
open Expr
open Assertions
open Base

(** Splits a [Dist] leaf over an [IndepProd] into the [*] of its two halves.

    [E ~ µ1 ⊗ µ2] and [fst E ~ µ1 * snd E ~ µ2] are the same assertion: an
    [IndepProd] asserts the independence of its two components by construction,
    which is exactly what the [*] between the halves asserts. So this is sound
    and complete in both directions, and the caller may apply it eagerly.

    Applied to every [Dist] leaf of the tree, including under a [Conditioning]
    -- but never to a [Conditioning]'s own [eta]. Splitting
    [C µ1 ⊗ µ2 -> (v1, v2) . P] would mean nesting
    [C µ1 -> v1 . C µ2 -> v2 . P], and unlike [*] the order of two conditionings
    matters to the solver, so both orders would have to be tried. See [TODO.md].

    Terminating: the rewrite only fires when [e.tau] is a [TPair], and it
    re-applies to halves typed with the two components, which are strict
    subterms of that type. Depth is bounded by the pair-nesting depth of
    [e.tau], not by the size of [e] -- [fst q] is a bigger expression than [q]
    when [q] isn't already a literal pair. *)
let split_indep_prod (p : assertion) : assertion * bool =
  let fired = ref false in
  (* A subtree in which nothing split is returned as it is, rather than rebuilt
     from equal parts. Not just tidiness: [aoat] recomputes the [precise] memo
     field, and the normalizing loop calls this on the whole of Q after every
     step, so rebuilding unconditionally makes every goal pay for a rule that
     fires on almost none of them. [phys_equal] is exactly the right test --
     [go] returns its own argument when it changes nothing. *)
  let rec go (p : assertion) : assertion =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> p
    | Dist (e, mu) -> go_dist p e mu
    | And ps -> go_list p (fun ps -> And ps) ps
    | Star ps -> go_list p (fun ps -> Star ps) ps
    | Exist (x, tau, p') ->
        let p'' = go p' in
        if phys_equal p'' p' then p else Exist (x, tau, p'') |> aoat
    | Conditioning ({ p = p'; _ } as cond) ->
        let p'' = go p' in
        if phys_equal p'' p' then p
        else Conditioning { cond with p = p'' } |> aoat
  and go_list (p : assertion) (mk : assertion list -> assertion_tree)
      (ps : assertion list) : assertion =
    let ps' = List.map ps ~f:go in
    if List.for_all2_exn ps ps' ~f:phys_equal then p else mk ps' |> aoat
  and go_dist (p : assertion) (e : typed_expr) (mu : distribution) : assertion =
    match (mu, is_pair_type e.tau) with
    | IndepProd (mu1, mu2), Some (tau1, tau2) ->
        fired := true;
        let proj (op : expr_un_op) (tau : basic_var_type) : typed_expr =
          { expr = Unop (op, e); tau } |> simplify_expr
        in
        let half op tau mu =
          let e' = proj op tau in
          go_dist (Dist (e', mu) |> aoat) e' mu
        in
        Star [ half First tau1 mu1; half Second tau2 mu2 ] |> aoat
    (* A well-typed [IndepProd] always has a pair output type, so the second
       case is unreachable rather than a silent decline -- but this is a
       rewrite, not a typechecker, so it leaves the leaf alone either way. *)
    | IndepProd _, None
    | ( ( BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
        | Marginal _ | Bind _ | Id _ ),
        _ ) ->
        p
  in
  let p' = go p in
  (p', !fired)
