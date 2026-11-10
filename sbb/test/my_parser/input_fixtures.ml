(** Building blocks for the parser and typechecker tests: whole input files as
    text, and the two entry points that run the front end on them without the
    [Stdlib.exit 1] that [parse_content] does on error. *)

open Ast.Types
open Ast.Syntax
open My_parser.Parser_utils
open My_parser.Parsed_file_t
open Base

(** A minimal input file: a comment, the given variable declarations (one per
    string, written as they would be in the file), no distribution or assertion
    definitions, [p] as the premise and [[true]] as the goal. *)
let input_file ?(vars = []) (p : string) : string =
  Printf.sprintf "// test\n%s%%\n%%\n\n%%\n\n%s\n|-\n[true]\n"
    (List.map vars ~f:(fun v -> v ^ "\n") |> String.concat)
    p

(** Parses a full input file and returns the raw AST for [p], before
    typechecking. *)
let parse_p (src : string) : assertion =
  let lexbuf = Lexing.from_string src in
  let _, (pf : parsed_file_ast) =
    My_parser.File_parser.main My_parser.Lexer.next_token lexbuf
  in
  pf.ast_p

(** Parses and typechecks a full input file end to end. *)
let typecheck_content (src : string) : parsed_file_ir Or_error.t =
  let lexbuf = Lexing.from_string src in
  let dd, (pf : parsed_file_ast) =
    My_parser.File_parser.main My_parser.Lexer.next_token lexbuf
  in
  preprocess_parsed_file (dd, pf) |> typecheck_parsed_file

(** Typechecks [p] as both premise and goal, skipping the parser. *)
let typecheck_assertion (ast_variables_types : variables_types) (p : assertion)
    : parsed_file_ir Or_error.t =
  typecheck_parsed_file
    {
      ast_variables_types;
      ast_assertion_definitions = [];
      ast_p = p;
      ast_q = p;
    }

(** The variables environment declaring exactly these identifiers, so a test
    does not have to spell an annotation once for the environment and again for
    the occurrence it expects to get back. *)
let env_of_idents (xs : Ir.Types.annotated_identifier list) :
    Ir.Types.variables_environment =
  List.map xs ~f:(fun x -> (x.id, x.tau))
