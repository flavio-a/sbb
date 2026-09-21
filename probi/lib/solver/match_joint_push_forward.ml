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

(** See the [.mli] for the contract. *)
let joint_push_forward (ctx : Z3.context) (p : assertion) (target : typed_expr)
    : (distribution * assertion list) option =
  let ps =
    match is_star (simplify_and_star p) with Some ps -> ps | None -> [ p ]
  in
  let vs = fv_expr target in
  (* The leaves that share a variable with the target are what the tuple is
     made of; everything else -- other Dist leaves, sure/pure facts, and
     conditionings -- is the frame. A Dist leaf is selected on its variables
     rather than on being a subexpression of the target, so that a pair leaf
     [(a, b) ~ µ] is picked up by a target mentioning [a] alone: the
     push-forward then reads [a] as [fst x]. *)
  let used, rest =
    List.partition_map ps ~f:(fun p' ->
        match p'.p with
        | Dist (e, mu) when not (is_empty (inter (fv_expr e) vs)) ->
            First (e, mu)
        | Dist _ | Pure _ | Sure _ | Relational _ | And _ | Exist _
        | Conditioning _ | Star _ ->
            Second p')
  in
  (* One leaf is the ordinary push-forward, which has its own wiring; this rule
     is for a target whose footprint spans several leaves. *)
  let%bind () = Option.some_if (List.length used >= 2) () in
  (* [x1 ~ µ1 * x2 ~ µ2 ⊢ (x1, x2) ~ µ1 ⊗ µ2], in premise order. *)
  let e_tuple = combine_expressions (List.map used ~f:fst) in
  let mu_tuple = combine_prod_distributions (List.map used ~f:snd) in
  (* The rule's side condition -- every variable of the target is owned by one
     of the leaves -- is left to the push-forward: a variable no leaf owns
     survives in the body as a program variable, which mk_bind refuses. *)
  let%bind mu =
    Match_push_forward.push_forward ~require_injective:false ctx e_tuple
      mu_tuple target
  in
  return (mu, rest)
