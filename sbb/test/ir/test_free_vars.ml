open Ir.Types
open Ir.Expr
open Ir.Distribution
open Test_common.Build
module Show = Test_common.Show

let n = size_ident "n"
let int_n = TIntegerBounded (BVar "n")

(* An occurrence of x : Int[n] mentions the size n. *)
let%expect_test _ =
  Show.fv (fv_expr (var_e "x" int_n));
  [%expect {| n, x |}]

(* Also through pairs. *)
let%expect_test _ =
  Show.fv (fv_expr (var_e "x" (TPair (TBoolean, int_n))));
  [%expect {| n, x |}]

(* No size variable: unchanged. *)
let%expect_test _ =
  Show.fv (fv_expr (var_e "x" (TIntegerBounded (BConst 4))));
  [%expect {| x |}]

(* Distribution-typed identifiers too, and the size of a uniform. *)
let%expect_test _ =
  Show.fv (fv_distribution (Id (dist_ident "mu" int_n)));
  [%expect {| mu, n |}]

let%expect_test _ =
  Show.fv (fv_distribution (Uniform (BVar n.id)));
  [%expect {| n |}]
