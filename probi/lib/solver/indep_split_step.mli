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
