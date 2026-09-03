(** Matching a goal's [e ~ µ] against the premise by pushing a distribution
    forward along a function. *)

open Ir.Distribution
open Ir.Expr

val push_forward :
  require_injective:bool ->
  Z3.context ->
  typed_expr ->
  distribution ->
  typed_expr ->
  distribution option
(** [push_forward ~require_injective ctx e1 mu1 target] answers the question
    "given [e1 ~ mu1] in P, what distribution does [target] follow?", when
    [target] can be read as a function [f] of [e1]. The answer is the
    push-forward [Bind (x, mu1, f x)], or [None] when the rule does not apply.

    The rule it implements is
    {v   e1 ~ mu1  |-  f(e1) ~ Bind(x, mu1, f x) v}
    which is sound for a plain [e1 ~ mu1] leaf with **no** injectivity
    requirement on [f]: the footprint of [e ~ mu] is [fv e], so reading the same
    variables through a coarser function loses information but owns no more. It
    does consume [e1 ~ mu1] whole -- there is no frame left over.

    [f] is found by rewriting rather than by search: [e1] and, when it is a
    literal pair, each of its structural halves, are replaced in [target] by the
    matching projection of a fresh binder (see
    {!Ir.Expr.replace_subexpressions}). So a [target] mentioning [x2] where P
    owns [((x1, x2), x3)] is expressed via [snd (fst _)], which is what a plain
    subexpression replacement could not do. [None] when nothing was replaced,
    ie. [target] does not mention [e1] at all.

    The rule's real side condition -- that [f] be a *deterministic* function,
    depending on no randomness besides [e1] -- is enforced by
    {!Ir.Distribution.mk_bind}, which rejects a body still mentioning a program
    variable. So a [target] like [x1 + y] against an owned [x1 ~ mu1], with [y]
    another program variable, gives [None]. Note this is stricter than
    UNIF-TRANS's [check_determinism], which also accepts a program variable that
    P *owns* (rule OWN-VAR-CHANGE): a [Bind] body may not mention program
    variables at all, because [Smtencoding] has no state accessors to encode one
    with.

    [require_injective] is for the caller matching against a [Conditioning]
    rather than a plain leaf. Pushing a conditioning forward turns the fibre
    over an outcome into a *mixture* of states satisfying the body, and [*] is
    not closed under mixtures; when [f] is injective the fibres are singletons
    and the rule is fine. It is checked with
    {!Smtencoding.Invert_functions.is_injective}, so [ctx] is only used on this
    path.

    An identity [f] returns [None]: that case is plain equality, which every
    caller tries first, and wrapping it in a [Bind] would only obscure the goal.
*)
