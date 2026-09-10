open Ir.Transformations
open State_t
open Normalizing_steps_t

(** Rewrites [E ~ µ1 ⊗ µ2] in Q into [fst E ~ µ1 * snd E ~ µ2], everywhere it
    occurs.

    Invertible, so it belongs here rather than among the goal-directed steps:
    the two forms are the same assertion, and splitting loses nothing. What it
    buys is that each half becomes an ordinary *-conjunct of Q and so goes
    through the whole solver -- the distribution search, C-CONS, conditioning
    instantiation, SMT -- instead of only through whatever rule was looking at
    the pair as a whole.

    Only Q. The same rewrite is sound in P, but a finer-grained premise is a
    different change with its own effects on the search, so it is left alone
    here. *)
let split_indep_prod_q =
  fire_of_flag ~f:(fun (state : goal) ->
      let q, fired = split_indep_prod state.q in
      ({ state with q }, fired))
