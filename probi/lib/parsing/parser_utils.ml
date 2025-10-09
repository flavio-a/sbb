(** parsing utilities *)

(** tries to parse what's inside lexbuf using lexer as a scanner; *)
let parse_content lexer lexbuf =
  try File_parser.main lexer lexbuf with
  | End_of_file -> exit 0
  | File_parser.Error ->
      Printf.eprintf "Parse error at offset %d\n" (Lexing.lexeme_start lexbuf);
      exit 1

let parse_file (filename : string) : File_parsing.parsed_file =
  In_channel.open_bin filename
  |> Lexing.from_channel
  |> parse_content Lexer.next_token
