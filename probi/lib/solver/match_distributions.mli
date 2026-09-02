(** Matching a goal's [e ~ mu] against the premise, via syntactic equality,
    constant expressions, UNIF-TRANS and pair-splitting. *)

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
          expression, change of variable via UNIF-TRANS, or a pair-split
          recombination) -- see {!find_matching_distr}. *)
  | DMConditioning of decorated_conditioning
      (** A [Conditioning] node of [P] whose list of expressions contains a
          match for the goal's expression. *)

val find_matching_distr :
  match_precise:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  (distr_match * assertion list * unifier list) option
(** Looks for something that can play the role of [e ~ µ] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression: no search in [p] is needed, and nothing is
      consumed from it.
    + direct syntactic equality with some [e1 ~ µ1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ µ1] in [p] when [µ1] is uniform and
      [e] is an invertible function of [e1].
    + failing all of the above on a pair-typed [e], the pair-split fallback,
      which retries the two halves separately with these same rules.

    Arguments:
    - [ctx] is the Z3 context, needed by UNIF-TRANS to check invertibility.
    - [lambda] is Λ, the goal's list of quantified identifiers (order matters);
      used both to recognize constant expressions and to reject unifiers that
      would depend on a variable quantified after the existential they
      instantiate.
    - [gamma] is Γ, the pure/sure context, used by UNIF-TRANS to check that the
      variables an invertible function depends on are already determined.
    - [p] is the premise P to search.
    - [e] and [mu] are the expression and distribution from the goal [e ~ mu].

    Returns [None] if no match is found, or if every candidate's unifiers fail
    the [lambda]-dependency check. Otherwise, returns:
    - the matching piece of [p], either a [Dist] leaf or a [Conditioning] whose
      list of expressions contains a match for [e] (wrapped as a [distr_match])
      -- in the constant-expression case, a [DMDist (e, µ_e)] is implicitly
      created in [p] as a sure-assertion and then via SURE-UNIT;
    - the rest of [p]'s *-conjuncts, ie. everything not used in the match;
    - the [unifier list] needed to instantiate existential variables so that the
      match holds. *)
