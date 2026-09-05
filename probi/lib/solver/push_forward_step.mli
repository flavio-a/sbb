(** The push-forward match offered as backtrackable alternatives. *)

open State_t
open Step_output_monad

val make_step_q_alternatives : Z3.context -> goal -> goal step_stmonad list
(** Every goal reachable from [state] by one push-forward match, in a
    deterministic order.

    The rule matches a great deal, and matching is not the same as being on the
    way to a proof: it consumes the premise leaf it matches whole, so a match
    that fires can take away a resource the rest of the proof needed. Wired into
    {!Match_distributions.find_matching_distr} (the [inline] mode) that choice
    is made once and for good, because the search commits to the first conjunct
    that matches.

    This is the other placement. The search is run once per premise conjunct,
    with {!Match_distributions.find_matching_distr}'s [restrict_to], so each
    conjunct that could justify the goal yields its own candidate and the caller
    decides between them by trying them -- see [Solver_search], which takes the
    first whose subtree closes. The conjuncts not offered to a given search are
    spliced back into its leftover, so each candidate consumes exactly one.

    Ordered Q-conjunct first, then premise conjunct, then (for a conditioning)
    the expression partitioning it.

    The empty list means no push-forward applies -- not that the goal is
    unprovable. Nothing is checked about the candidates beyond the match itself:
    a candidate can perfectly well be a dead end, which is what the caller
    backtracking over them is for. *)
