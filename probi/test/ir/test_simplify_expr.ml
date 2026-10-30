open Ir.Expr
open Ir.Types
open Test_common.Build
module Show = Test_common.Show

let x1 = var_e "x1" TInteger
let x2 = var_e "x2" TInteger
let x3 = var_e "x3" TInteger

(* fst/snd of a literal pair should beta-reduce, not stay as fst(x1, x2) *)
let%expect_test "fst of literal pair reduces" =
  fst_e (pair x1 x2) |> simplify_expr |> Show.expr;
  [%expect {| x1 |}]

let%expect_test "snd of literal pair reduces" =
  snd_e (pair x1 x2) |> simplify_expr |> Show.expr;
  [%expect {| x2 |}]

(* fst/snd of a non-literal pair-typed expression is left alone *)
let%expect_test "fst of non-literal pair is unchanged" =
  let p = var_e "p" (TPair (TInteger, TInteger)) in
  fst_e p |> simplify_expr |> Show.expr;
  [%expect {| fst(p) |}]

(* (fst p, snd p) simplifies to p *)
let%expect_test "pair of fst, snd is simplified" =
  let p = var_e "p" (TPair (TInteger, TInteger)) in
  pair (fst_e p) (snd_e p) |> simplify_expr |> Show.expr;
  [%expect {| p |}]

let v1 = var_e "v1" TInteger
let v2 = var_e "v2" TInteger
let v3 = var_e "v3" TInteger

(* Equality between literal pairs splits into a conjunction of component
   equalities. *)
let%expect_test "equality of literal pairs splits" =
  binop_at Equal TBoolean (pair x1 x2) (pair v1 v2)
  |> simplify_expr |> Show.expr;
  [%expect {| v1 = x1 ∧ v2 = x2 |}]

(* Nested pairs (ie. tuples) fully flatten in one pass. *)
let%expect_test "equality of nested literal pairs fully flattens" =
  binop_at Equal TBoolean (pair x1 (pair x2 x3)) (pair v1 (pair v2 v3))
  |> simplify_expr |> Show.expr;
  [%expect {| v1 = x1 ∧ v2 = x2 ∧ v3 = x3 |}]

(* Disequality splits into a disjunction, by De Morgan. *)
let%expect_test "disequality of literal pairs splits" =
  binop_at NotEqual TBoolean (pair x1 x2) (pair v1 v2)
  |> simplify_expr |> Show.expr;
  [%expect {| x1 ≠ v1 ∨ x2 ≠ v2 |}]

(* Equality between opaque (non-literal) pair-typed expressions splits via
   fst/snd projections.

   TODO: this may prevent rewritings of p in q. For now let's keep it like this,
   but worth flagging for future attention. *)
let%expect_test "equality of non-literal pairs splits via projections" =
  let p = var_e "p" (TPair (TInteger, TInteger)) in
  let q = var_e "q" (TPair (TInteger, TInteger)) in
  binop_at Equal TBoolean p q |> simplify_expr |> Show.expr;
  [%expect {| fst(p) = fst(q) ∧ snd(p) = snd(q) |}]

(* Equality between one opaque and one literal pair, splits via
   projections and reorder. *)
let%expect_test "equality literal/non-literal via projections" =
  let p = var_e "p" (TPair (TInteger, TInteger)) in
  binop_at Equal TBoolean p (pair x1 x2) |> simplify_expr |> Show.expr;
  [%expect {| x1 = fst(p) ∧ x2 = snd(p) |}]

(* Domain-specific rewrites (see [Expr_gen.domain_simplifications]) run after
   the core pass, which has already folded the literal here. *)
let%expect_test "modular arithmetic rewrite after constant folding" =
  let ( % ) e p = binop Mod e (int_e p) in
  binop Plus (x1 % 5) (int_e 7 % 5) % 5 |> simplify_expr |> Show.expr;
  [%expect {| x1 + 2 % 5 |}]

(* ... and the core pass runs again afterwards, so the equality the rewrite
   exposes folds to [true] instead of going to Z3. *)
let%expect_test "modular arithmetic rewrite exposes a trivial equality" =
  let ( % ) e p = binop Mod e (int_e p) in
  binop Equal (binop Plus (x1 % 5) x2 % 5) (binop Plus x1 x2 % 5)
  |> simplify_expr |> Show.expr;
  [%expect {| true |}]

(* Modulo a size n the result is bounded by n, though n itself is a plain Int;
   modulo any other Int variable it stays unbounded. *)
let%expect_test "modulo a size is bounded by the size" =
  let n = id_e (size_ident "n") in
  let k = var_e "k" (TIntegerBounded (BVar "n")) in
  let show e = (recompute_types e).tau |> Show.basic_var_type in
  show (binop Mod (binop Plus k x1) n);
  show (binop Mod (binop Plus k x1) x2);
  show (binop Plus k k);
  show (ternary TInteger (var_e "c" TBoolean) k k);
  [%expect {|
    Int[n]
    Int
    Int
    Int[n]
    |}]
