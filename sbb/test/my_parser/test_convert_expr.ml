(** Tests conversion of AST expressions to IR *)

open Ast.Syntax
open Ir.Types
open Ir.Expr
open Test_common.Build
open Input_fixtures
open Base
module Show = Test_common.Show

let convert vars (e : syntax_expr) : typed_expr Or_error.t =
  Ir_of_ast.Expr.convert_expr vars None e

let print_conversion (expected : typed_expr) (v : typed_expr Or_error.t) : unit
    =
  Show.or_error ~prefix:""
    ~ok:(fun v ->
      if equal_typed_expr expected v then "ok"
      else "mismatch: got " ^ show_typed_expr v)
    v

let print_error (v : typed_expr Or_error.t) : unit =
  Show.or_error ~prefix:""
    ~ok:(fun v -> "unexpected success: " ^ show_typed_expr v)
    v

let%expect_test _ =
  let p = ident ~qualifier:VarUniversal "p" TReal in
  let expr : syntax_expr = Binop (NotEqual, ValR 0.0, Id "p") in
  let expected = binop_at NotEqual TBoolean (real_e 0.0) (id_e p) in
  convert (env_of_idents [ p ]) expr |> print_conversion expected;
  [%expect {| ok |}]

(* Pairs and comma *)
let%expect_test _ =
  let q = ident "q" (TPair (TBoolean, TInteger)) in
  let expr : syntax_expr =
    Binop (Equal, Binop (Comma, ValB true, ValI 42), Id "q")
  in
  let expected =
    binop_at Equal TBoolean (pair (bool_e true) (int_e 42)) (id_e q)
  in
  convert (env_of_idents [ q ]) expr |> print_conversion expected;
  [%expect {| ok |}]

(* Ternary op with a comparison as the guard *)
let%expect_test _ =
  let x = ident "x" TInteger in
  let a = ident "a" TInteger in
  let b = ident "b" TInteger in
  let expr : syntax_expr =
    TernaryOp (Binop (Equal, Id "x", ValI 2), Id "a", Id "b")
  in
  let expected =
    ternary TInteger
      (binop_at Equal TBoolean (id_e x) (int_e 2))
      (id_e a) (id_e b)
  in
  convert (env_of_idents [ x; a; b ]) expr |> print_conversion expected;
  [%expect {| ok |}]

(* Ternary op: the guard must be boolean *)
let%expect_test _ =
  let x = ident "x" TInteger in
  let expr : syntax_expr = TernaryOp (Id "x", ValI 1, ValI 2) in
  convert (env_of_idents [ x ]) expr |> print_error;
  [%expect {| ternary opeartor has guard of type Int |}]

(* Ternary op: the two branches must have the same type *)
let%expect_test _ =
  let expr : syntax_expr = TernaryOp (ValB true, ValI 1, ValB false) in
  convert [] expr |> print_error;
  [%expect {| Sub-expressions have different types (Int and Bool) |}]

(* marginals(...) equality *)
let%expect_test _ =
  let mu = ident ~qualifier:VarUniversal "mu" TReal in
  let expr : syntax_expr =
    MarginalEq (Uniform (BConst 4), [ 0 ], Uniform (BConst 4))
  in
  convert (env_of_idents [ mu ]) expr
  |> Show.or_error ~prefix:"" ~ok:(fun e -> show_basic_var_type e.tau);
  [%expect {| Bool |}]
