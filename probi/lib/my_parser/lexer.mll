{
  open File_parser
  (* open Repl_parser *)
  exception Error of string
}

let whitespace = [' ''\t']+
let newline = '\n'

let alpha = ['a'-'z' 'A'-'Z']
let id = alpha ('_' | alpha | ['0'-'9'])*

let digit = ['0'-'9']

rule next_token = parse
  | whitespace                            { next_token lexbuf }
  | newline                               { Lexing.new_line lexbuf; EOL }
  (* This trims line comments: everything after "//" up to the end of the line is dropped.
     Where a comment may appear is decided by the grammar (file_parser.mly) *)
  | "//" [^ '\n']* newline                { Lexing.new_line lexbuf; COMMENT }

  | digit+ as i                           { INT (int_of_string i) }
  | "f" (digit? "." digit+ as f)          { FLOAT (float_of_string f) }
  | '+'                                   { PLUS }
  | '-'                                   { MINUS }
  | '*'                                   { TIMES }
  | '^'                                   { XOR }
  | '%'                                   { MOD }
  (* | '/'                                   { Parser.DIV } *)
  | '?'                                   { QUESTIONMARK }

  (* | "<-"                                  { TAKES } *)
  | "->"                                  { PUTS }
  | ":="                                  { DEFINED }
  (* | "%"                                   { SECTIONEND } *)
  | "@universal"                          { VAR_UNIVERSAL }
  | "@prob"                               { VAR_PROBABILITY }
  | "@size"                               { VAR_SIZE }

  | '='                                   { EQUAL }
  | "!="                                  { NOTEQUAL }
  | "<="                                  { LESSOREQUAL }
  | '<'                                   { LANGLE }
  | ">="                                  { GREATEROREQUAL }
  | '>'                                   { RANGLE }
  | "/\\"                                 { AND }
  | "\\/"                                 { OR }
  | "true"                                { TRUE }
  | "false"                               { FALSE }
  | "fst"                                 { FST }
  | "snd"                                 { SND }
  | "marginals"                           { MARGINALS }

  | "Ber"                                 { BERNOULLI }
  | "U"                                   { UNIFORM }
  | "|-"                                  { ENTAILS }
  | "("                                   { LPAREN }
  | ")"                                   { RPAREN }
  | "["                                   { LBRACKET }
  | "]"                                   { RBRACKET }
  | "{"                                   { LBRACE }
  | "}"                                   { RBRACE }
  | "E"                                   { EXISTS }
  | "C"                                   { CONDITION }
  | "."                                   { DOT }
  | ":"                                   { COLON }
  | ","                                   { COMMA }
  | "~"                                   { TILDE }
  | "|"                                   { ALMOSTSURE }
  | "|_"                                  { LFLOOR }
  | "_|"                                  { RFLOOR }
  | "own"                                 { OWN }

  | "Bool"                                { BOOL_T }
  | "Int"                                 { INT_T }
  | "Real"                                { REAL_T }
  | "Distr"                               { DISTR_T }

  | id as i                               { IDENTIFIER i }
  | eof                                   { EOF }
  | _ as c
    { raise (Error (Printf.sprintf "At offset %d: unexpected character %c.\n" (Lexing.lexeme_start lexbuf) c)) }
