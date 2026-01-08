(** Parsing utilities *)

open Typechecking.Typecheck
open Base.Or_error
open Assertions.Types
open Parsed_file

let typecheck_parsed_file (dd : distribution_definitions) (f : parsed_file) :
    unit Base.Or_error.t =
  let vt = f.variables_types in
  check_distribution_definitions vt dd >>= fun _ ->
  check_assertion_definitions vt dd f.assertion_definitions >>= fun _ ->
  tag ~tag:"Error in definition of p"
    (check_single_assertion_definitions vt dd f.assertion_definitions f.p)
  >>= fun _ ->
  tag ~tag:"Error in definition of q"
    (check_single_assertion_definitions vt dd f.assertion_definitions f.q)

let preprocess_parsed_file (dd : distribution_definitions) (pf : parsed_file) :
    parsed_file =
  let dd = Inline_distributions.simplify_defs dd in
  let process_one_assertion =
    Fun.compose Assertions.Utils.flatten_and_star
      (Inline_distributions.inline_distribution_definitions dd)
  in
  {
    variables_types = pf.variables_types;
    assertion_definitions =
      List.map
        (fun (i, p) -> (i, process_one_assertion p))
        pf.assertion_definitions;
    p = process_one_assertion pf.p;
    q = process_one_assertion pf.q;
  }

(** Tries to parse what's inside lexbuf using lexer as a scanner; *)
let parse_content lexer lexbuf : parsed_file =
  try
    let dd, f = File_parser.main lexer lexbuf in
    let typecheck = typecheck_parsed_file dd f in
    if Result.is_error typecheck then (
      iter_error typecheck ~f:(fun e ->
          Printf.printf "Type error: %s\n" (Base.Error.to_string_mach e));
      exit 1)
    else preprocess_parsed_file dd f
  with
  | End_of_file -> exit 0
  | File_parser.Error ->
      let curr = lexbuf.Lexing.lex_curr_p in
      let line = curr.Lexing.pos_lnum in
      let cnum = curr.Lexing.pos_cnum - curr.Lexing.pos_bol in
      let tok = Lexing.lexeme lexbuf in
      Printf.eprintf "Parse error at line %d, column %d (token %s)\n" line cnum
        tok;
      exit 1

let parse_file (filename : string) : parsed_file =
  In_channel.open_bin filename
  |> Lexing.from_channel
  |> parse_content Lexer.next_token
