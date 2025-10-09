(** parsing utilities *)

(** tries to parse what's inside lexbuf using lexer as a scanner; *)
let parse_content lexer lexbuf =
  try
    File_parser.main lexer lexbuf
  with
  | End_of_file -> exit 0
  | File_parser.Error ->
      Printf.eprintf "Parse error at offset %d\n" (Lexing.lexeme_start lexbuf);
      exit 1

let parse_file (filename : string) =
  let read_file = In_channel.open_bin filename in
  let lexbuf = Lexing.from_channel read_file in
  parse_content Lexer.next_token lexbuf
