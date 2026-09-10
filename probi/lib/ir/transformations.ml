(** Syntactic transformations of assertions that preserve the semantics *)

open Assertions
open Transformations_utils.Basic
open Transformations_utils.Lift_exists
open Transformations_utils.Merge_and
open Transformations_utils.Split_indep_prod

(** Simplifies *- and ∧-conjuncts: replace empty ones with [[true]], removes
    unary ones, flattens nested ones, removes |true| from conjuncts *)
let simplify_and_star : assertion -> assertion = simplify_and_star

(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)
let bunched_assertions : assertion -> assertion list = bunched_assertions

(** Uses [|.| ∧ P] <-> [|.| * P] to lift all sure (and pure) assertions in * at
    the top of a bunch. *)
let sure_no_and : assertion -> assertion = sure_no_and

(** Lift all existential quantifiers in the current bunch at the top of the
    bunch. *)
let lift_exists_bunch = lift_exists_bunch

(** Transform [x1 ~ mu1 ∧ x2 ~ mu2] into
    [∃ mu12 . ([marginals(mu12) = (mu1, mu2)] ∧ (x1, x2) ~ mu12)]. *)
let merge_and_dist : assertion -> assertion = merge_and_dist

(** Transform every [E ~ µ1 ⊗ µ2] leaf into [fst E ~ µ1 * snd E ~ µ2], including
    under a [Conditioning] but never on its [eta]. Also returns whether it fired
    anywhere. *)
let split_indep_prod : assertion -> assertion * bool = split_indep_prod
