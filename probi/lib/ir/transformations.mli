open Expr
open Assertions

val simplify_and_star : assertion -> assertion
(** Simplifies *- and ∧-conjuncts: replace empty ones with [[true]], removes
    unary ones, flattens nested ones, removes |true| from conjuncts *)

val bunched_assertions : assertion -> assertion list
(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)

val sure_no_and : assertion -> assertion
(** Uses [|.| ∧ P] <-> [|.| * P] to lift all sure (and pure) assertions in * at
    the top of a bunch. *)

val split_sure : typed_expr -> assertion
(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure in smaller expressions. *)
