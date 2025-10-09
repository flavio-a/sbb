%token COMMENT
%token DEFINED ":="
%token SECTIONEND "%"
%token ENTAILS "|-"

%type <File_parsing.variables_types> variables_types
%type <File_parsing.distribution_definitions> distribution_definitions
%type <File_parsing.assertion_definitions> assertion_definitions
%type <(Ast.assertion * Ast.assertion)> entailment
%start <File_parsing.parsed_file> main

%{
  (* open Ast *)
%}

%%

variables_types:
  | COMMENT
    { [] }
  | id = IDENTIFIER ":" t = var_type EOL rest = variables_types
    { (id, t) :: rest }

distribution_definitions:
  | COMMENT
    { [] }
  | id = IDENTIFIER ":=" mu = distribution EOL rest = distribution_definitions
    { (id, mu) :: rest }

assertion_definitions:
  | COMMENT
    { [] }
  | id = IDENTIFIER ":=" p = assertion EOL rest = assertion_definitions
    { (id, p) :: rest }

entailment:
  | p = assertion "|-" q = assertion 
    { Printf.printf "entailment\n"; (p, q) }
  | p = assertion EOL "|-" EOL q = assertion 
    { (p, q) }

file:
  | COMMENT vt = variables_types dd = distribution_definitions ad = assertion_definitions pq = entailment
    { let (p, q) = pq in { variables_types = vt; distribution_definitions = dd; assertion_definitions = ad; p = p; q = q} }

main:
  | EOL res = file EOL EOF
    { res }
  | EOL res = file EOF
    { res }
  | res = file EOL EOF
    { res }
  | res = file EOF
    { res }

%%
