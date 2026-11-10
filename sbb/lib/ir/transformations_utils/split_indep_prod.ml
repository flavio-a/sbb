(** [E ~ µ1 ⊗ µ2 ⊣⊢ fst E ~ µ1 * snd E ~ µ2] *)

open Types
open Distribution
open Expr
open Assertions
open Base

(** Whether any [Dist] leaf reachable by {!split_indep_prod} carries an
    [IndepProd]. Allocation-free and short-circuiting. *)
let rec has_indep_prod (p : assertion) : bool =
  match p.p with
  | Pure _ | Sure _ | Relational _ -> false
  | Dist (_, IndepProd _) -> true
  | Dist (_, _) -> false
  | And ps | Star ps -> List.exists ps ~f:has_indep_prod
  | Exist (_, _, p') -> has_indep_prod p'
  | Conditioning { p = p'; _ } -> has_indep_prod p'

(** Transform [E ~ µ1 ⊗ µ2] into [fst E ~ µ1 * snd E ~ µ2].

    Applied to every [Dist] leaf of the tree, but never to a [Conditioning]'s
    own [eta]. Splitting [C µ1 ⊗ µ2 -> (v1, v2) . P] would mean nesting
    [C µ1 -> v1 . C µ2 -> v2 . P], and unlike [*] the order of two conditionings
    matters to the solver, so both orders would have to be tried. See [TODO.md].
*)
let split_indep_prod (p : assertion) : assertion * bool =
  (* Each [go] returns the rewritten subtree together with whether anything
     split inside it. A subtree in which nothing split is returned as it is,
     rather than rebuilt for efficiency. *)
  let rec go (p : assertion) : assertion * bool =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> (p, false)
    | Dist (e, mu) -> go_dist p e mu
    | And ps -> go_list p (fun ps -> And ps) ps
    | Star ps -> go_list p (fun ps -> Star ps) ps
    | Exist (x, tau, p') ->
        let p'', fired = go p' in
        if fired then (Exist (x, tau, p'') |> aoat, true) else (p, false)
    | Conditioning ({ p = p'; _ } as cond) ->
        let p'', fired = go p' in
        if fired then (Conditioning { cond with p = p'' } |> aoat, true)
        else (p, false)
  and go_list (p : assertion) (mk : assertion list -> assertion_tree)
      (ps : assertion list) : assertion * bool =
    let ps', fireds = List.map ps ~f:go |> List.unzip in
    if List.exists fireds ~f:Fn.id then (mk ps' |> aoat, true) else (p, false)
  and go_dist (p : assertion) (e : typed_expr) (mu : distribution) :
      assertion * bool =
    match (mu, is_pair_type e.tau) with
    | IndepProd (mu1, mu2), Some (tau1, tau2) ->
        let proj (op : expr_un_op) (tau : basic_var_type) : typed_expr =
          { expr = Unop (op, e); tau } |> simplify_expr
        in
        let half op tau mu =
          let e' = proj op tau in
          fst (go_dist (Dist (e', mu) |> aoat) e' mu)
        in
        (Star [ half First tau1 mu1; half Second tau2 mu2 ] |> aoat, true)
    (* A well-typed [IndepProd] always has a pair output type, so the second
       case is unreachable rather than a silent decline -- but this is a
       rewrite, not a typechecker, so it leaves the leaf alone either way. *)
    | IndepProd _, None
    | ( ( BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
        | Marginal _ | Bind _ | Id _ ),
        _ ) ->
        (p, false)
  in
  (* Functionally equivalent to just `go`, but it's faster *)
  if has_indep_prod p then go p else (p, false)
