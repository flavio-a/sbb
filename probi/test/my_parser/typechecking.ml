(** Tests typechecking in Ir_of_ast *)

open Ast.Types
open Ast.Syntax
open My_parser.Parser_utils
open My_parser.Parsed_file_t
open Base

let print_or_error (v : 'a Or_error.t) : unit =
  match v with
  | Ok _ -> Stdlib.print_endline "Successful!"
  | Error e -> Stdlib.print_endline (Error.to_string_hum e)

(* Using an undefined variable *)
let%expect_test _ =
  let ast_variables_types : variables_types = [] in
  let p : assertion = Dist ((Id "x", 1), BernoulliF 0.0) in
  typecheck_parsed_file
    {
      ast_variables_types;
      ast_assertion_definitions = [];
      ast_p = p;
      ast_q = p;
    }
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable x is not defined in arithmetic expression")
    |}]

(* Ber(p) need p to be a real *)
let%expect_test _ =
  let ast_variables_types : variables_types =
    [ ("p", { var_type = Basic Boolean; qualifier = VarUniversal }) ]
  in
  let p : assertion = Dist ((Id "p", 1), BernoulliI "p") in
  typecheck_parsed_file
    {
      ast_variables_types;
      ast_assertion_definitions = [];
      ast_p = p;
      ast_q = p;
    }
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p" "Variable p in Ber(p) should be a real variable")
    |}]

(* Distribution can't depend on a program variable *)
let%expect_test _ =
  let ast_variables_types : variables_types =
    [
      ("p", { var_type = Basic Real; qualifier = VarProgram });
      ("x", { var_type = Basic Boolean; qualifier = VarProgram });
    ]
  in
  let p : assertion = Dist ((Id "x", 1), BernoulliI "p") in
  typecheck_parsed_file
    {
      ast_variables_types;
      ast_assertion_definitions = [];
      ast_p = p;
      ast_q = p;
    }
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable p has qualifier VarProgram, not allowed in this context")
    |}]

(* Variable must match the type of the distribution *)
let%expect_test _ =
  let ast_variables_types : variables_types =
    [ ("x", { var_type = Basic Integer; qualifier = VarProgram }) ]
  in
  let p : assertion = Dist ((Id "x", 1), BernoulliF 0.5) in
  typecheck_parsed_file
    {
      ast_variables_types;
      ast_assertion_definitions = [];
      ast_p = p;
      ast_q = p;
    }
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "(x : Int) ~ (Ber(0.50) : Distr(Bool)), but they have different types")
    |}]
