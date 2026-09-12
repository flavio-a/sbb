(** Tests for transformation from syntax assertions to solver assertions.

    This is basically testing the computation of annotations. *)

open Base
open Ast.Syntax
open Ir.Printer
open Solver_fixtures
module Show = Test_common.Show

let print_assertion (p : Ir.Assertions.assertion) : unit =
  string_of_assertion p |> Show.line

(* Basic things *)
let%expect_test _ =
  Star
    [
      (* Id "P"; *)
      Pure (Binop (NotEqual, ValR 0.0, Id "p"));
      And
        [
          Dist ((Id "k", 1), BernoulliF 0.5);
          Sure (Binop (Equal, Id "c", Binop (Xor, Id "k", Id "m")), 1);
        ];
      Dist ((Id "m", 1), BernoulliI "p");
    ]
  |> solver_of_syntax |> print_assertion;
  [%expect
    {| [(0.00 ≠ p)] * (k{1} ~ Ber(0.50) ∧ |(c{1} = (k{1} ⊕ m{1}))|) * m{1} ~ Ber(p) |}]

(* Conditioning: extract the correct expressions *)
let%expect_test _ =
  let cond =
    Conditioning
      ( BernoulliF 0.5,
        "v",
        Star
          [
            Pure (Binop (NotEqual, ValB true, Id "v"));
            Sure (Binop (Equal, Id "c", Binop (Xor, Id "k", Id "v")), 1);
            And
              [
                Dist ((Id "k", 1), BernoulliF 0.5);
                Sure (Binop (Equal, Id "v", Binop (Or, Id "k", Id "m")), 1);
              ];
            Dist ((Id "m", 1), BernoulliI "p");
            Sure (Binop (Equal, Id "v", Id "c"), 2);
          ] )
    |> solver_of_syntax
  in
  cond |> print_assertion;
  Ir.Assertions.is_conditioning cond
  |> Option.value_exn |> Ir.Assertions.partition_exprs
  |> List.iter ~f:(fun a -> Ir.Printer.string_of_expr a |> Show.line);
  [%expect
    {|
    C Ber(0.50) -> v . ([(true ≠ v)] * |(c{1} = (k{1} ⊕ v))| * (k{1} ~ Ber(0.50) ∧ |(v = (k{1} ∨ m{1}))|) * m{1} ~ Ber(p) * |(v = c{2})|)
    (k{1} ∨ m{1})
    c{2}
    |}]
