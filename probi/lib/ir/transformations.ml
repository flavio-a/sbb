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

(** Transform [x1 ~ mu1 ∧ x2 ~ mu2] -> [(x1, x2) ~ mu12]. Output the new
    assertion and the new variable [mu12], together with its qualifier (that may
    contain additional constraints). *)
let merge_and_dist :
    Environment.variables_environment ->
    assertion ->
    Environment.variables_environment * assertion =
  Transformations_utils.Merge_and.merge_and_dist
