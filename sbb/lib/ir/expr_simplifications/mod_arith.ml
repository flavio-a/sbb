(** See the [.mli] for the rule and its justification. *)

open Types
open Expr_types
open Base

(** [strip p e] removes every [_ % p] in [e] that is reachable from the root
    through [+], [-] and [*] only -- ie. the ones an enclosing [_ % p] makes
    redundant. Returns [e] itself when there is none.

    A rebuilt [+]/[-]/[*] node gets type [TInteger]: dropping a [% p] widens the
    range of the operand, so the bound the node carried may no longer hold,
    while [TInteger] is always sound. Bounds on inner nodes are only trusted
    after [Expr_gen.recompute_types] anyway, and [Types.is_same_type] does not
    distinguish [TInteger] from a bounded integer. *)
let rec strip (p : int) (e : 'd typed_expr) : 'd typed_expr =
  match e.expr with
  | Binop (Mod, e', { expr = ValI q; _ }) when Int.equal q p -> strip p e'
  | Binop (((Plus | Minus | Times) as op), a, b) ->
      let a' = strip p a in
      let b' = strip p b in
      if phys_equal a' a && phys_equal b' b then e
      else { expr = Binop (op, a', b'); tau = TInteger }
  | Id _ | ValI _ | ValB _ | ValR _ | Unop _ | Binop _ | TernaryOp _
  | DistributionEq _ | ProbOf _ ->
      e

(** The rewrite at one node, once its children are done. *)
let rewrite_node (e : 'd typed_expr) : 'd typed_expr =
  match e.expr with
  | Binop (Mod, e1, ({ expr = ValI p; _ } as e2)) when p > 0 ->
      let e1' = strip p e1 in
      if phys_equal e1' e1 then e
      else { expr = Binop (Mod, e1', e2); tau = e.tau }
  | _ -> e

let rec simplify (e : 'd typed_expr) : 'd typed_expr =
  let wrap_in_tau expr = { expr; tau = e.tau } in
  match e.expr with
  | Id _ | ValI _ | ValB _ | ValR _ | DistributionEq _ | ProbOf _ -> e
  | Unop (op, e1) ->
      let e1' = simplify e1 in
      if phys_equal e1' e1 then e else Unop (op, e1') |> wrap_in_tau
  | Binop (op, e1, e2) ->
      let e1' = simplify e1 in
      let e2' = simplify e2 in
      (if phys_equal e1' e1 && phys_equal e2' e2 then e
       else Binop (op, e1', e2') |> wrap_in_tau)
      |> rewrite_node
  | TernaryOp (eg, e1, e2) ->
      let eg' = simplify eg in
      let e1' = simplify e1 in
      let e2' = simplify e2 in
      if phys_equal eg' eg && phys_equal e1' e1 && phys_equal e2' e2 then e
      else TernaryOp (eg', e1', e2') |> wrap_in_tau
