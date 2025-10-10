(** parsing utilities *)

(** tries to parse what's inside lexbuf using lexer as a scanner; *)
let parse_content lexer lexbuf =
  try File_parser.main lexer lexbuf |> File_parsing.preprocess_parsed_file with
  | End_of_file -> exit 0
  | File_parser.Error ->
      let curr = lexbuf.Lexing.lex_curr_p in
      let line = curr.Lexing.pos_lnum in
      let cnum = curr.Lexing.pos_cnum - curr.Lexing.pos_bol in
      let tok = Lexing.lexeme lexbuf in
      Printf.eprintf "Parse error at line %d, column %d (token %s)\n" line cnum
        tok;
      exit 1

let parse_file (filename : string) : File_parsing.parsed_file =
  In_channel.open_bin filename
  |> Lexing.from_channel
  |> parse_content Lexer.next_token
