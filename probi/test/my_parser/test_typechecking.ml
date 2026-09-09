(** Tests typechecking in Ir_of_ast *)

open Ast.Types
open Ast.Syntax
open Input_fixtures
open Base
module Show = Test_common.Show

let print_or_error (v : 'a Or_error.t) : unit =
  Show.or_error ~prefix:"" ~ok:(fun _ -> "Successful!") v

(* Using an undefined variable *)
let%expect_test _ =
  typecheck_assertion [] (Dist ((Id "x", 1), BernoulliF 0.0)) |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable x is not defined in arithmetic expression")
    |}]

(* Ber(p) need p to be a real *)
let%expect_test _ =
  typecheck_assertion
    [ ("p", { var_type = Basic Boolean; qualifier = VarUniversal }) ]
    (Dist ((Id "p", 1), BernoulliI "p"))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p" "Variable p in Ber(p) should be a real variable")
    |}]

(* Distribution can't depend on a program variable *)
let%expect_test _ =
  typecheck_assertion
    [
      ("p", { var_type = Basic Real; qualifier = VarProgram });
      ("x", { var_type = Basic Boolean; qualifier = VarProgram });
    ]
    (Dist ((Id "x", 1), BernoulliI "p"))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable p has qualifier VarProgram, not allowed in this context")
    |}]

(* Variable must match the type of the distribution *)
let%expect_test _ =
  typecheck_assertion
    [ ("x", { var_type = Basic Integer; qualifier = VarProgram }) ]
    (Dist ((Id "x", 1), BernoulliF 0.5))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "(x : Int) ~ (Ber(0.50) : Distr(Bool)), but they have different types")
    |}]

(* End-to-end: a chained ternary with comparison guards, resembling the
   tab-hash-unif pattern ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02), typechecks
   successfully. *)
let%expect_test _ =
  input_file
    ~vars:
      [
        "x0 : Int[4] @universal";
        "t00 : Int[32]";
        "t01 : Int[32]";
        "t02 : Int[32]";
        "t0x0 : Int[32]";
      ]
    "|(t0x0 = ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02)){1}|"
  |> typecheck_content |> print_or_error;
  [%expect {| Successful! |}]

(* End-to-end error case: the two branches of a ternary have different
   types. *)
let%expect_test _ =
  input_file
    ~vars:[ "x : Bool @universal"; "a : Int[4] @universal" ]
    "[x ? a : x]"
  |> typecheck_content |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Sub-expressions have different types (Int[4] and Bool)")
    |}]
