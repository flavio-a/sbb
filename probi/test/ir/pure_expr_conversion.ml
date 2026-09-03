open Ir.Types
open Ir.Expr
open Ir.Distribution
open Base

let mk_id (id : string) (tau : basic_var_type) : typed_expr =
  {
    expr =
      Id
        {
          id;
          idx = None;
          tau = { var_type = TBasic tau; qualifier = VarProgram };
        };
    tau;
  }

let int_lit (n : int) : typed_expr = { expr = ValI n; tau = TInteger }

let print_pure (e : Ir.Expr_gen.pure_expr option) : unit =
  (match e with
    | None -> "None"
    | Some e -> Ir.Expr_gen.show_typed_expr Ir.Expr_gen.pp_nothing e)
  |> Stdlib.print_endline

(* ========================================================================== *)
(* pure_of_typed_expr *)

let%expect_test "a distribution-free expression converts" =
  (* (x + 1) % 10 *)
  let x = mk_id "x" TInteger in
  let sum = { expr = Binop (Plus, x, int_lit 1); tau = TInteger } in
  let e = { expr = Binop (Mod, sum, int_lit 10); tau = TInteger } in
  let pure = pure_of_typed_expr e in
  (* Round-tripping is the identity, which is the property that matters here:
     the conversion only changes the type index, never the term. *)
  Option.map pure ~f:(fun p -> equal_typed_expr (typed_expr_of_pure p) e)
  |> Option.value_map ~default:"None" ~f:Bool.to_string
  |> Stdlib.print_endline;
  [%expect {| true |}]

let%expect_test "program variables are not this function's business" =
  (* mk_bind is what rejects a program variable in a Bind body; the conversion
     itself is happy with one. *)
  mk_id "x" TInteger |> pure_of_typed_expr |> print_pure;
  [%expect {| { expr = x; tau = Int } |}]

let%expect_test "ProbOf does not convert" =
  let e = { expr = ProbOf (Uniform 10, IntegerV 3); tau = TReal } in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]

let%expect_test "DistributionEq does not convert" =
  let e =
    { expr = DistributionEq (Uniform 10, BernoulliF 0.5); tau = TBoolean }
  in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]

let%expect_test "a distribution nested deep in the expression is still found" =
  let x = mk_id "x" TInteger in
  let prob = { expr = ProbOf (Uniform 10, IntegerV 3); tau = TReal } in
  let inner = { expr = Binop (Plus, x, prob); tau = TReal } in
  let e = { expr = Unop (Not, inner); tau = TBoolean } in
  pure_of_typed_expr e |> print_pure;
  [%expect {| None |}]
