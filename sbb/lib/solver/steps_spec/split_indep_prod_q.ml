open Ir.Transformations
open State_t
open Normalizing_steps_t

(** Rewrites [E ~ µ1 ⊗ µ2] in Q into [fst E ~ µ1 * snd E ~ µ2], everywhere it
    occurs.

    Only Q. The same rewrite is sound in P, but a finer-grained premise is a
    different change with its own effects on the search, so it is left alone
    here. *)
let split_indep_prod_q =
  fire_of_flag ~f:(fun (state : goal) ->
      let q, fired = split_indep_prod state.q in
      ({ state with q }, fired))
