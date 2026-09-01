(** Matching of a uniform distribution through a function, via rule C-TRANS. *)

(* open Ir.Types *)
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t
open Unifiers
open Match_distributions

val match_uniform_transform :
  match_precise:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  typed_expr ->
  bool
(** Matches expressions through C-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)] *)

val find_matching_distr :
  match_precise:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  (distr_match * assertion list * unifier list) option
(** Looks for something that can play the role of [e ~ mu] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression (see {!constant_expr_distribution}): no
      search in [p] is needed, and nothing is consumed from it.
    + direct syntactic equality with some [e1 ~ mu1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ mu1] in [p] when [mu1] is uniform
      and [e] is an invertible function of [e1].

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
      -- in the constant-expression case, a [DMDist (e, mu_e)] is implicitly
      created in [p] as a sure-assertion and then via SURE-UNIT;
    - the rest of [p]'s *-conjuncts, ie. everything not used in the match;
    - the [unifier list] needed to instantiate existential variables so that the
      match holds. *)
