(** Parsing utilities *)

open Ir_of_ast.Types
open Ir_of_ast.Assertions
open Ast.Types
open Parsed_file_t
open Base
open Base.Or_error.Let_syntax

let add_pure_constraints constrs p =
  let constrs' =
    List.map constrs ~f:(fun e -> Ir.Assertions.Pure e |> Ir.Assertions.aoat)
  in
  Ir.Assertions.Star (p :: constrs') |> Ir.Assertions.aoat

let typecheck_parsed_file (pf : parsed_file_ast) : parsed_file_ir Or_error.t =
  let%bind vt, constrs = convert_variables_types pf.ast_variables_types in
  let%bind ads = check_assertion_definitions vt pf.ast_assertion_definitions in
  let%bind p =
    Or_error.tag ~tag:"Error in definition of p"
      (check_single_assertion_definitions vt ads pf.ast_p)
  in
  let%bind q =
    Or_error.tag ~tag:"Error in definition of q"
      (check_single_assertion_definitions vt ads pf.ast_q)
  in
  return { p = add_pure_constraints constrs p; q; variables_types = vt }

let preprocess_parsed_file
    ((dd, pf) : distribution_definitions * parsed_file_ast) : parsed_file_ast =
  let dd = Inline_distributions.simplify_defs dd in
  let process_one_assertion =
    Inline_distributions.inline_distribution_definitions dd
  in
  {
    ast_variables_types = pf.ast_variables_types;
    ast_assertion_definitions =
      List.map
        ~f:(fun (i, p) -> (i, process_one_assertion p))
        pf.ast_assertion_definitions;
    ast_p = process_one_assertion pf.ast_p;
    ast_q = process_one_assertion pf.ast_q;
  }

(** Tries to parse what's inside lexbuf using lexer as a scanner; *)
let parse_content lexer lexbuf : parsed_file_ir =
  (try File_parser.main lexer lexbuf with
    | End_of_file -> Stdlib.exit 1
    | File_parser.Error ->
        let curr = lexbuf.Lexing.lex_curr_p in
        let line = curr.Lexing.pos_lnum in
        let cnum = curr.Lexing.pos_cnum - curr.Lexing.pos_bol in
        let tok = Lexing.lexeme lexbuf in
        Stdlib.Printf.eprintf "Parse error at line %d, column %d (token '%s')\n"
          line cnum tok;
        Stdlib.exit 1)
  |> preprocess_parsed_file |> typecheck_parsed_file
  |> fun pf ->
  match pf with
  | Ok pf -> pf
  | Error err ->
      Stdlib.Printf.eprintf "Type error:\n";
      Stdlib.Printf.eprintf "%s\n" (Error.to_string_hum err);
      Stdlib.exit 1

let parse_file (filename : string) : parsed_file_ir =
  In_channel.open_bin filename
  |> Lexing.from_channel
  |> parse_content Lexer.next_token
