(** Matching a goal's [e ~ mu] against the premise, via syntactic equality,
    constant expressions and UNIF-TRANS. *)

open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t
open Unifiers

(** The piece of the premise [P] found to justify a goal [e ~ mu], as returned
    by {!find_matching_distr}. *)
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

val find_matching_distr :
  ?restrict_to:assertion ->
  push_forward:bool ->
  allow_own_var_change:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  distr_match_result option
(** Looks for something that can play the role of [e ~ µ] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression: no search in [p] is needed, and nothing is
      consumed from it.
    + direct syntactic equality with some [e1 ~ µ1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ µ1] in [p] when [µ1] is uniform and
      [e] is an invertible function of [e1].
    + the push-forward rule, when [push_forward] is set: [e] matches [e1 ~ µ1]
      in [p] when [e] is *any* deterministic function [f] of [e1], and then [e]
      follows [Bind (x, µ1, f x)]. See {!Push_forward}. Last because it is the
      most permissive: it subsumes many premises that are not on the way to a
      proof, and it consumes the leaf it matches whole.

    Against a conditioning [C eta -> v . body] of [p], the premise expression is
    [v] itself and the target is what [body] says [e] is: each [r] with
    [|e = r|] among the sure equalities of [body] (a partition expression being
    the case [r = v]) is matched against [v ~ eta] by the rules above. So
    [|e = v ⊕ c|] on a uniform [eta] matches through UNIF-TRANS and an injective
    [r] through the push-forward; the [r] found is reported in the
    [DMConditioning], since C-CONS must then relate the goal's binder to [v] as
    [r], not by renaming. For that to be sound [r] must be a function of [v] and
    quantified variables alone, so here the rules run with
    [allow_own_var_change] off whatever the caller asked for.

    Arguments:
    - [push_forward] enables the push-forward rule.
    - [allow_own_var_change] lets UNIF-TRANS determinize the other variables of
      the invertible function through OWN-VAR-CHANGE (a change of variable in P)
      when they are owned in [p], rather than requiring them quantified. Only
      sound when the goal being matched is precise. See
      {!Uniform_transfer.match_uniform_transform}.
    - [ctx] is the Z3 context, needed by UNIF-TRANS to check invertibility.
    - [lambda] is Λ, the goal's list of quantified identifiers (order matters);
      used both to recognize constant expressions and to reject unifiers that
      would depend on a variable quantified after the existential they
      instantiate.
    - [gamma] is Γ, the pure/sure context, used by UNIF-TRANS to check that the
      variables an invertible function depends on are already determined.
    - [p] is the premise P to search.
    - [restrict_to], when given, narrows the search to that assertion instead of
      the whole of [p] -- for a caller that wants to enumerate the matches
      against one *-conjunct at a time rather than take the first one found. [p]
      is still what the rules see as "the premise", so UNIF-TRANS's determinism
      check is unaffected: a change of variable rewrites P rather than consuming
      from it.
    - [e] and [mu] are the expression and distribution from the goal [e ~ mu].

    Returns [None] if no match is found, or if every candidate's unifiers fail
    the [lambda]-dependency check. Otherwise, returns a {!distr_match_result}:
    - [matched] is the matching piece of [p], either a [Dist] leaf or a
      [Conditioning] whose list of expressions contains a match for [e] (wrapped
      as a [distr_match]) -- in the constant-expression case, a
      [DMDist (e, µ_e)] is implicitly created in [p] as a sure-assertion and
      then via SURE-UNIT;
    - [frame] is the rest of [p]'s *-conjuncts, ie. everything not used in the
      match;
    - [unifiers] is the [unifier list] needed to instantiate existential
      variables so that the match holds. *)
