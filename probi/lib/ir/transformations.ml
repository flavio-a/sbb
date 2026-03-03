(** Syntactic transformations of assertions that preserve the semantics *)

open Expr
open Assertions

(** Simplifies *- and ∧-conjuncts: replace empty ones with [[true]], removes
    unary ones, flattens nested ones, removes |true| from conjuncts *)
let simplify_and_star : assertion -> assertion =
  Transformations_utils.Basic.simplify_and_star

(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)
let bunched_assertions : assertion -> assertion list =
  Transformations_utils.Basic.bunched_assertions

(** Uses [|.| ∧ P] <-> [|.| * P] to lift all sure (and pure) assertions in * at
    the top of a bunch. *)
let sure_no_and : assertion -> assertion =
  Transformations_utils.Basic.sure_no_and

(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure in smaller expressions.
    Effectively, it produces a list of typed expressions. *)
let split_sure : typed_expr -> typed_expr list =
  Transformations_utils.Basic.split_sure

(** Normalizes equalities. Normalized equalities have identifiers on the left
    first and sorted lexicografically. *)
let normalize_equalities : typed_expr -> typed_expr =
  Transformations_utils.Basic.normalize_equalities

(** Lift all existential quantifiers in the current bunch at the top of the
    bunch. Uses names free w.r.t. a given set. *)
let lift_exists_bunch = Transformations_utils.Basic.lift_exists_bunch

(** Transform [x1 ~ mu1 ∧ x2 ~ mu2] into
    [∃ mu12 . ([marginals(mu12) = (mu1, mu2)] ∧ (x1, x2) ~ mu12)]. *)
let merge_and_dist : assertion -> assertion =
  Transformations_utils.Merge_and.merge_and_dist
