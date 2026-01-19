(** Tests for transformation from syntax assertions to solver assertions.

    This is basically testing the computation of annotations. *)

open Base
open Assertions.Syntax
open Solver.Assertions_utils
open Solver.Printer

let print_assertion (p : Solver.Solver_assertions_t.assertion) : unit =
  string_of_assertion Test_utils.vars p |> Stdio.print_endline

(* Basic things *)
let%expect_test _ =
  Star
    [
      Id "P";
      Pure (Comparison (NotEqual, ValI 0, Id "c"));
      And
        [
          Dist ((Id "k", 1), BernoulliF 0.5);
          Sure (Comparison (Equal, Id "c", Binop (Xor, Id "k", Id "m")), 1);
        ];
      Dist ((Id "m", 1), BernoulliI "p");
    ]
  |> solver_of_syntax |> print_assertion;
  [%expect
    {| P * [0 ≠ c] * (k<1> ~ Ber(0.50) ∧ |c<1> = k<1> ⊕ m<1>|) * m<1> ~ Ber(p) |}]

(* Conditioning: extract the correct expressions *)
let%expect_test _ =
  let cond =
    Conditioning
      ( BernoulliF 0.5,
        "v",
        Star
          [
            Pure (Comparison (NotEqual, ValI 0, Id "c"));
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
    |> solver_of_syntax
  in
  cond |> print_assertion;
  let exprs = (is_conditioning cond |> Option.value_exn).exprs in
  List.iter
    ~f:(fun (a, i) ->
      Int.to_string i ^ " - " ^ show_aexpr a |> Stdio.print_endline)
    exprs;
  [%expect
    {|
    C Ber(0.50) -> v . ([0 ≠ c] * |c<1> = k<1> ⊕ v| * (k<1> ~ Ber(0.50) ∧ |v = k<1> + m<1>|) * m<1> ~ Ber(p) * |v = c<2>|)
    1 - k + m
    2 - c
    |}]
