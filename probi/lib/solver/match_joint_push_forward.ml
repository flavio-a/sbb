(** Matching a distribution through a function of *several* premise leaves.

    From [x1 ~ µ1 * ... * xn ~ µn] owned in P and a goal expression [e] over the
    [xi], concludes [e ~ Bind (x, µ1 ⊗ ... ⊗ µn, f x)]. See the [.mli] for the
    rule and its side conditions. *)

open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open Ir.Transformations_utils.Merge_and
open Base
open Base.Option.Let_syntax

type slot = { e : typed_expr; mu : distribution; aliases : typed_expr list }
(** One component of the tuple the joint distribution is over: an expression the
    premise says follows [mu], together with the aliases of that expression --
    other expressions the premise says are equal to it, to be rewritten to it in
    the target before the push-forward. A [Dist] leaf has none; a conditioning
    has one per partition expression beyond the first. *)

(** The slot a conditioning [C eta -> v . body] fills, if any: the partition
    expressions of the body are all equal to [v] inside it, so
    [C eta -> v . (|E = v| * B)] entails [E ~ eta] for each of them (weaken the
    body, then C-UNIT). Those sharing a variable with the target are kept, and
    since they are one and the same sample of [eta], they share one slot: the
    first is the representative and the others its aliases.

    A literal pair is preferred as the representative, so that a component
    mention in the target ([x1] for an alias [(x1, x2)]) still reads as a
    projection of the binder through {!Match_push_forward}'s rewrite map.

    [None] when no partition expression meets the target: the conditioning is
    frame. *)
let slot_of_conditioning (vs : var_set) (cond : decorated_conditioning) :
    slot option =
  let is_pair (e : typed_expr) : bool =
    match e.expr with Binop (Comma, _, _) -> true | _ -> false
  in
  let aliases =
    partition_exprs cond
    |> List.filter ~f:(fun e -> not (is_empty (inter (fv_expr e) vs)))
  in
  let%bind representative =
    Option.first_some (List.find aliases ~f:is_pair) (List.hd aliases)
  in
  let aliases =
    List.filter aliases ~f:(fun e -> not (equal_typed_expr e representative))
  in
  return { e = representative; mu = cond.eta; aliases }

(** See the [.mli] for the contract. *)
let joint_push_forward (ctx : Z3.context) (p : assertion) (target : typed_expr)
    : (distribution * assertion list) option =
  let ps =
    match is_star (simplify_and_star p) with Some ps -> ps | None -> [ p ]
  in
  let vs = fv_expr target in
  (* The leaves that share a variable with the target are what the tuple is
     made of; everything else -- other Dist leaves and conditionings, sure and
     pure facts -- is the frame. A Dist leaf is selected on its variables
     rather than on being a subexpression of the target, so that a pair leaf
     [(a, b) ~ µ] is picked up by a target mentioning [a] alone: the
     push-forward then reads [a] as [fst x]. *)
  let used, rest =
    List.partition_map ps ~f:(fun p' ->
        match p'.p with
        | Dist (e, mu) when not (is_empty (inter (fv_expr e) vs)) ->
            First { e; mu; aliases = [] }
        | Conditioning cond -> (
            match slot_of_conditioning vs cond with
            | Some slot -> First slot
            | None -> Second p')
        | Dist _ | Pure _ | Sure _ | Relational _ | And _ | Exist _ | Star _ ->
            Second p')
  in
  (* One leaf is the ordinary push-forward, which has its own wiring; this rule
     is for a target whose footprint spans several leaves. *)
  let%bind () = Option.some_if (List.length used >= 2) () in
  (* Every alias becomes its slot's representative, so that the push-forward
     sees one expression per sample. *)
  let target =
    List.concat_map used ~f:(fun { e; aliases; _ } ->
        List.map aliases ~f:(fun alias -> (alias, e)))
    |> function
    | [] -> target
    | rewrites -> replace_subexpressions rewrites target |> fst
  in
  (* [x1 ~ µ1 * x2 ~ µ2 ⊢ (x1, x2) ~ µ1 ⊗ µ2], in premise order. *)
  let e_tuple = combine_expressions (List.map used ~f:(fun s -> s.e)) in
  let mu_tuple =
    combine_prod_distributions (List.map used ~f:(fun s -> s.mu))
  in
  (* The rule's side condition -- every variable of the target is owned by one
     of the leaves -- is left to the push-forward: a variable no leaf owns
     survives in the body as a program variable, which mk_bind refuses. *)
  let%bind mu =
    Match_push_forward.push_forward ~require_injective:false ctx e_tuple
      mu_tuple target
  in
  return (mu, rest)
