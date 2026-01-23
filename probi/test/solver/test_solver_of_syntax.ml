(** Tests for transformation from syntax assertions to solver assertions.

    This is basically testing the computation of annotations. *)

open Base
open Ast.Syntax
open Solver.Assertions_utils
open Ir.Printer

let print_assertion (p : Ir.Assertions.assertion) : unit =
  string_of_assertion p |> Stdio.print_endline

(* Basic things *)
let%expect_test _ =
  Star
    [
      (* Id "P"; *)
      Pure (Comparison (NotEqual, ValR 0.0, Id "p"));
      And
        [
          Dist ((Id "k", 1), BernoulliF 0.5);
          Sure (Comparison (Equal, Id "c", Binop (Xor, Id "k", Id "m")), 1);
        ];
      Dist ((Id "m", 1), BernoulliI "p");
    ]
  |> Test_utils.solver_of_syntax |> print_assertion;
  [%expect
    {| [0.00 ≠ p] * (k<1> ~ Ber(0.50) ∧ |c<1> = k<1> ⊕ m<1>|) * m<1> ~ Ber(p) |}]

(* Conditioning: extract the correct expressions *)
let%expect_test _ =
  let cond =
    Conditioning
      ( BernoulliF 0.5,
        "v",
        Star
          [
            Pure (Comparison (NotEqual, ValB true, Id "v"));
            Sure (Comparison (Equal, Id "c", Binop (Xor, Id "k", Id "v")), 1);
            And
              [
                Dist ((Id "k", 1), BernoulliF 0.5);
                Sure
                  (Comparison (Equal, Id "v", Binop (Plus, Id "k", Id "m")), 1);
              ];
            Dist ((Id "m", 1), BernoulliI "p");
            Sure (Comparison (Equal, Id "v", Id "c"), 2);
          ] )
    |> Test_utils.solver_of_syntax
  in
  cond |> print_assertion;
  let exprs = (is_conditioning cond |> Option.value_exn).exprs in
  List.iter
    ~f:(fun (a, i) ->
      Int.to_string i ^ " - " ^ Ir.Expr.show_aexpr a.expr |> Stdio.print_endline)
    exprs;
  [%expect
    {|
    C Ber(0.50) -> v . ([true ≠ v] * |c<1> = k<1> ⊕ v| * (k<1> ~ Ber(0.50) ∧ |v = k<1> + m<1>|) * m<1> ~ Ber(p) * |v = c<2>|)
    1 - k + m
    2 - c
    |}]
