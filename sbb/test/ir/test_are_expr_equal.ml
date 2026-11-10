open Ir.Types
open Ir.Expr
open Test_common.Build
module Show = Test_common.Show

(* ========================================================================== *)
(* are_expr_equal *)

let%expect_test "eta-expansion: (fst q, snd q) is recognized equal to q" =
  let q = var_e "q" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  are_expr_equal (pair (fst_e q) (snd_e q)) q |> Show.bool;
  [%expect {| true |}]

let%expect_test "unrelated opaque pairs are not equal" =
  let p = var_e "p" (TPair (TBoolean, TBoolean)) in
  let q = var_e "q" (TPair (TBoolean, TBoolean)) in
  are_expr_equal p q |> Show.bool;
  [%expect {| false |}]
