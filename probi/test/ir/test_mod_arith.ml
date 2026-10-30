open Ir.Expr
open Ir.Types
open Test_common.Build
module Show = Test_common.Show

let simplify = Ir.Expr_simplifications.Mod_arith.simplify
let x = var_e "x" TInteger
let y = var_e "y" TInteger
let z = var_e "z" TInteger
let n = var_e "n" TInteger
let ( % ) e p = binop Mod e (int_e p)
let ( + ) = binop Plus
let ( - ) = binop Minus
let ( * ) = binop Times

(* The rule as stated: a reduced left operand under the same modulus, for each
   ring operation. *)
let%expect_test "left operand, plus" =
  ((x % 5) + y) % 5 |> simplify |> Show.expr;
  [%expect {| x + y % 5 |}]

let%expect_test "left operand, minus" =
  ((x % 5) - y) % 5 |> simplify |> Show.expr;
  [%expect {| x - y % 5 |}]

let%expect_test "left operand, times" =
  x % 5 * y % 5 |> simplify |> Show.expr;
  [%expect {| x * y % 5 |}]

let%expect_test "right operand" =
  (x + (y % 5)) % 5 |> simplify |> Show.expr;
  [%expect {| x + y % 5 |}]

let%expect_test "both operands" =
  ((x % 5) + (y % 5)) % 5 |> simplify |> Show.expr;
  [%expect {| x + y % 5 |}]

(* The reduction can sit anywhere in a chain of ring operations. *)
let%expect_test "nested chain" =
  ((x % 5) + y) * z % 5 |> simplify |> Show.expr;
  [%expect {| x + y * z % 5 |}]

let%expect_test "idempotence" =
  x % 5 % 5 |> simplify |> Show.expr;
  [%expect {| x % 5 |}]

(* Inner reductions are removed only when the outer one is in place: here the
   subterm is rewritten, the top-level [+] is not. *)
let%expect_test "rewrites a subterm" =
  (((x % 5) + y) % 5) + z |> simplify |> Show.expr;
  [%expect {| x + y % 5 + z |}]

(* What the rule must leave alone. *)
let%expect_test "different moduli are unchanged" =
  ((x % 3) + y) % 5 |> simplify |> Show.expr;
  [%expect {| x % 3 + y % 5 |}]

let%expect_test "non-literal modulus is unchanged" =
  binop Mod (binop Mod x n + y) n |> simplify |> Show.expr;
  [%expect {| x % n + y % n |}]

let%expect_test "reduction under a non-ring operator is unchanged" =
  let b = var_e "b" TBoolean in
  binop Mod (ternary TInteger b (x % 5) y) (int_e 5) |> simplify |> Show.expr;
  [%expect {| b ? x % 5 : y % 5 |}]

let%expect_test "no outer reduction, unchanged" =
  (x % 5) + y |> simplify |> Show.expr;
  [%expect {| x % 5 + y |}]

(* Callers rely on the input coming back physically unchanged when nothing
   fires. *)
let%expect_test "unchanged input is returned as is" =
  let e = ((x % 3) + y) % 5 in
  Base.phys_equal (simplify e) e |> Show.bool;
  [%expect {| true |}]

(* A rebuilt ring node is typed [TInteger]; the outer node keeps its type. *)
let%expect_test "rebuilt node is retyped, outer node keeps its type" =
  let sum = binop_at Plus (TIntegerBounded (BConst 10)) (x % 5) y in
  let e = binop_at Mod (TIntegerBounded (BConst 5)) sum (int_e 5) in
  let e' = simplify e in
  Show.basic_var_type e'.tau;
  (match e'.expr with
  | Binop (Mod, inner, _) -> Show.basic_var_type inner.tau
  | _ -> Show.line "unexpected shape");
  [%expect {|
    Int[5]
    Int
    |}]
