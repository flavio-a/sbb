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

(* Parses a full input file end-to-end (parser + typechecker), without going
   through [parse_content]'s [Stdlib.exit 1] on error, so error cases can be
   inspected directly. *)
let typecheck_content (src : string) : parsed_file_ir Or_error.t =
  let lexbuf = Lexing.from_string src in
  let dd, (pf : parsed_file_ast) =
    My_parser.File_parser.main My_parser.Lexer.next_token lexbuf
  in
  preprocess_parsed_file (dd, pf) |> typecheck_parsed_file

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

(* End-to-end: a chained ternary with comparison guards, resembling the
   tab-hash-unif pattern ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02), typechecks
   successfully. *)
let%expect_test _ =
  typecheck_content
    "// test\n\
     x0 : Int[4] @universal\n\
     t00 : Int[32]\n\
     t01 : Int[32]\n\
     t02 : Int[32]\n\
     t0x0 : Int[32]\n\
     %\n\
     %\n\n\
     %\n\n\
     |(t0x0 = ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02)){1}|\n\
     |-\n\
     [true]\n"
  |> print_or_error;
  [%expect {| Successful! |}]

(* End-to-end error case: the two branches of a ternary have different
   types. *)
let%expect_test _ =
  typecheck_content
    "// test\n\
     x : Bool @universal\n\
     a : Int[4] @universal\n\
     %\n\
     %\n\n\
     %\n\n\
     [x ? a : x]\n\
     |-\n\
     [true]\n"
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Sub-expressions have different types (Int[4] and Bool)")
    |}]
