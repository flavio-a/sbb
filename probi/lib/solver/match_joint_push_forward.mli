(** Matching a goal's [e ~ µ] against the premise by pushing the joint
    distribution of several premise leaves forward along a function. *)

open Ir.Distribution
open Ir.Expr
open Ir.Assertions

val joint_push_forward :
  Z3.context ->
  assertion ->
  typed_expr ->
  (distribution * assertion list) option
(** [joint_push_forward ctx p target] answers the question "what distribution
    does [target] follow, given P?", when [target] is a function of variables
    that P owns in *several* separate [*]-leaves. The answer is that
    distribution together with the leaves of [p] the rule did not consume, or
    [None] when the rule does not apply.

    The rule it implements is
    {v
      e1 ~ µ1 * ... * en ~ µn  |-  f(e1, ..., en) ~ Bind(x, µ1 ⊗ ... ⊗ µn, f(π1 x, ..., πn x))
    v}
    ie. [e1 ~ µ1 * e2 ~ µ2 ⊢ (e1, e2) ~ µ1 ⊗ µ2] -- the meaning of [*] on two
    distributions, see [Ir.Transformations_utils.Merge_and.merge_distr_star] --
    followed by the ordinary push-forward of the tuple,
    {!Match_push_forward.push_forward}. As for that rule, [f] need not be
    injective, and the leaves it is built from are consumed whole.

    The leaves selected are the [Dist] leaves of [p] sharing a variable with
    [target], in premise order; the tuple is nested to the left as
    [Merge_and.combine_expressions] builds it. A leaf is selected on its
    variables, not on being a subexpression of [target], so an owned pair
    [(a, b) ~ µ] serves a [target] mentioning [a] alone, read as [fst _]. Every
    other leaf -- the [Dist]s sharing nothing with [target], sure and pure
    facts, and conditionings -- is returned as the frame.

    The side condition that [f] be a deterministic function of the selected
    leaves -- ie. that every variable of [target] be owned by one of them -- is
    enforced by {!Ir.Distribution.mk_bind} through the push-forward: a variable
    of [target] no leaf owns survives in the body as a program variable and is
    refused. Quantified variables are fine, they are deterministic.

    [None] when fewer than two leaves are selected. One leaf is the ordinary
    push-forward, whose place in the search is governed by [--push-forward];
    this rule is for a footprint that spans several leaves, and keeping the two
    disjoint keeps it from re-offering a step the search already took. *)
