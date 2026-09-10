(** Instantiating a pair-typed distribution evar to an [IndepProd], offered as
    backtrackable alternatives. *)

open State_t
open Step_output_monad

type guard = Z3.context -> goal -> Ir.Expr.typed_expr -> bool
(** Decides whether a goal [E ~ ?µ] at a pair type is worth splitting, given the
    state it sits in and the pair-typed [E].

    The step is non-invertible and its dead ends are expensive -- an abandoned
    branch drags its whole subtree through conditioning instantiation and the
    SMT fallback before being discarded -- so it is only offered where it has
    some chance of closing. This is that filter, kept a parameter so which one
    is used stays a one-line change at the call site while the trade-off is
    being measured. *)

val guard_both : guard
(** Fires only when the ordinary distribution search can match *both*
    projections of [E] against a fresh evar. That is essentially the
    precondition the match-level pair split used to enforce, so it is the
    closest analogue of the behaviour this step replaces.

    A half that is itself pair-typed is recursed into rather than asked about
    whole -- it will be split in its turn, and the distribution search has no
    rule for a pair target at all, so asking would refuse every nested pair.

    Two deliberate approximations, both acceptable in something that is a filter
    rather than a decision procedure:
    - the two probes each see the whole premise and are not threaded, so a
      candidate passes even when both halves would need the same premise leaf.
      The caller backtracking over it is what catches that.
    - the probes run without the push-forward rule, to keep the guard cheap and
      out of {!Local_config.invert_functions_timeout} twice per candidate.
      UNIF-TRANS still applies, which is what a half like [¬d] needs. *)

val guard_either : guard
(** {!guard_both} with [||]: one matched projection is enough.

    Strictly more permissive, and the reason to want it is a half that has to be
    matched *whole* because it is not itself an independent product. The
    recursion in {!guard_both} refuses such a half -- it asks for both of *its*
    projections, which is the wrong question -- and with [&&] that refusal sinks
    the entire split. Under [||] the other half carries the candidate, and the
    awkward one becomes an ordinary conjunct for the rest of the solver to deal
    with.

    Properly, the search would learn to match a pair target whole, which is a
    change to {!Match_distributions.find_matching_distr} rather than to a guard.
    Until then this is the cheaper way to stop that case being refused outright.

    Not the default, on the measurements below. It changes no verdict on the
    corpus, and it costs more than it looks like it should:
    - [ot-indep-fixed] goes 0.032s -> 0.050s while offering the *same* four
      candidates. The cost is not exploration but the guard itself: [&&] stops
      as soon as the first projection fails, whereas [||] must then go on and
      probe the second, paying its UNIF-TRANS invertibility queries. So [||] is
      the more expensive test precisely on the candidates both guards refuse.
    - it admits candidates on one input, [multiparty-sum-bluebell] (two, one of
      them a dead end), where {!guard_both} admits none. The goal there is
      [(x2, v1) ~ ?µ] with [v1] a conditioning variable, so the [snd] half is a
      delta and matches while [fst] does not. Splitting it is soundly valid -- a
      deterministic half is independent of everything -- but [x2 ~ ?µ1] is then
      unprovable, and the verdict does not move.

    So it is real, and it is the case this guard exists for, but on this corpus
    it buys nothing and is charged for on a goal that never needed it. *)

val make_step_q_alternatives :
  ?guard:guard -> Z3.context -> goal -> goal step_stmonad list
(** Every goal reachable from [state] by instantiating one pair-typed
    distribution evar of Q to an [IndepProd] of two fresh ones, in a
    deterministic order.

    A goal [E ~ ?µ] with [E] pair-typed says nothing about whether [E]'s two
    components are independent. Choosing [?µ := ?µ1 ⊗ ?µ2] decides that they
    are, which {!Ir.Transformations.split_indep_prod} then turns into
    [fst E ~ ?µ1 * snd E ~ ?µ2] -- two ordinary conjuncts, each free to be
    proved by any rule in the solver rather than only by the distribution
    search. That is sound (it proves a stronger goal) but not invertible: the
    components may well be correlated, and then the choice is a dead end. Hence
    alternatives to backtrack over, and hence [guard].

    Candidates come from Q's top-level [*]-conjuncts (or from Q itself when it
    is a single [Dist]), in Q order. Nothing below an [And] or inside a
    [Conditioning] is offered: those are what [merge_and_dist] and C-CONS are
    for, and they run first.

    The evar must already be quantified in [Λ] -- the two fresh ones are
    inserted immediately before it, so that the unifier binding it depends only
    on variables quantified earlier and passes {!Unifiers.checks_unifier_deps}.
    An evar absent from [Λ] is declined rather than guessed at.

    The empty list means no split applies -- not that the goal is unprovable.
    Nothing is checked beyond [guard], which is a heuristic: a candidate can
    perfectly well be a dead end, which is what the caller backtracking over
    them is for. *)
