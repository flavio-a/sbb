open Ir.Types
open Ir.Expr
open Ir.Distribution
open Test_common.Build
open Base
module Show = Test_common.Show

let print_pure (e : Ir.Expr_gen.pure_expr option) : unit =
  Show.option (Ir.Expr_gen.show_typed_expr Ir.Expr_gen.pp_nothing) e

(* ========================================================================== *)
(* pure_of_typed_expr *)

let%expect_test "a distribution-free expression converts" =
  (* (x + 1) % 10 *)
  let x = var_e "x" TInteger in
  let e =
    binop_at Mod TInteger (binop_at Plus TInteger x (int_e 1)) (int_e 10)
  in
  let pure = pure_of_typed_expr e in
  (* Round-tripping is the identity, which is the property that matters here:
     the conversion only changes the type index, never the term. *)
  Option.map pure ~f:(fun p -> equal_typed_expr (typed_expr_of_pure p) e)
  |> Show.option Bool.to_string;
  [%expect {| true |}]

let%expect_test "program variables are not this function's business" =
  (* mk_bind is what rejects a program variable in a Bind body; the conversion
     itself is happy with one. *)
  var_e "x" TInteger |> pure_of_typed_expr |> print_pure;
  [%expect {| { expr = x; tau = Int } |}]

let%expect_test "ProbOf does not convert" =
  let e = { expr = ProbOf (Uniform (BConst 10), IntegerV 3); tau = TReal } in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]

let%expect_test "DistributionEq does not convert" =
  let e =
    {
      expr = DistributionEq (Uniform (BConst 10), BernoulliF 0.5);
      tau = TBoolean;
    }
  in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]

let%expect_test "a distribution nested deep in the expression is still found" =
  let x = var_e "x" TInteger in
  let prob = { expr = ProbOf (Uniform (BConst 10), IntegerV 3); tau = TReal } in
  let e = unop_at Not TBoolean (binop_at Plus TReal x prob) in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]
