(** A size variable [n] in Λ is never substituted, renamed or removed while some
    type still refers to it by name. *)

open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Solver.State_t
open Solver.Normalizing_steps_t
open Test_common.Build
module Show = Test_common.Show

let n = size_ident "n"
let n_e = id_e n
let x_bounded = ident "x" (TIntegerBounded (BVar "n"))
let unif_x = Dist (id_e x_bounded, Uniform (BVar "n")) |> aoat

(* [y ~ U(n)]-like resource over a plain Int variable, mentioning [n] in P *)
let sure e = Sure e |> aoat
let eq a b = binop Ir.Expr.Equal a b

let goal ~gamma ~p ~q : goal =
  {
    prog_vars = [ ("x", TBasic (TIntegerBounded (BVar "n"))) ];
    lambda = [ QISize "n" ];
    gamma;
    p;
    q;
  }

let print_output (out : step_output) : unit =
  match out with
  | NotFired g -> "NotFired\n" ^ Solver.Printer.string_of_goal g |> Show.line
  | Fired gs ->
      "Fired\n"
      ^ String.concat "\n--\n" (List.map Solver.Printer.string_of_goal gs)
      |> Show.line

let%expect_test "as_rewrite does not substitute n = 5" =
  let p = Star [ unif_x; sure (binop Ir.Expr.LessOrEqual n_e n_e) ] |> aoat in
  let q = sure (binop Ir.Expr.LessOrEqual n_e (int_e 7)) in
  goal ~gamma:[ eq n_e (int_e 5) ] ~p ~q
  |> Solver.Steps_spec.As_rewrite.as_rewrite |> print_output;
  [%expect
    {|
    NotFired
    Lambda:
      ∀ n : size
    Gamma:
      n = 5
    P: x ~ U(n) * |(n ≤ n)|
    Q: |(n ≤ 7)|
    |}]

let%expect_test "as_rewrite does not substitute 5 = n" =
  let p = Star [ unif_x; sure (binop Ir.Expr.LessOrEqual n_e n_e) ] |> aoat in
  let q = sure (binop Ir.Expr.LessOrEqual n_e (int_e 7)) in
  goal ~gamma:[ eq (int_e 5) n_e ] ~p ~q
  |> Solver.Steps_spec.As_rewrite.as_rewrite |> print_output;
  [%expect
    {|
    NotFired
    Lambda:
      ∀ n : size
    Gamma:
      5 = n
    P: x ~ U(n) * |(n ≤ n)|
    Q: |(n ≤ 7)|
    |}]

let%expect_test "remove_variables keeps n when Q mentions x : Int[n]" =
  goal ~gamma:[] ~p:pure_true ~q:unif_x
  |> Solver.Steps_spec.Remove_variables.remove_variables |> print_output;
  [%expect
    {|
    NotFired
    Lambda:
      ∀ n : size
    Gamma:

    P: [true]
    Q: x ~ U(n)
    |}]
