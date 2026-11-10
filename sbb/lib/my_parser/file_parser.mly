%token COMMENT
%token DEFINED ":="
// %token SECTIONEND "%"
%token ENTAILS "|-"
%token VAR_UNIVERSAL "@universal"
%token VAR_PROBABILITY "@prob"
%token VAR_SIZE "@size"

%type <Ast.Types.variables_types> variables_types
%type <Ast.Types.distribution_definitions> distribution_definitions
%type <Ast.Types.assertion_definitions> assertion_definitions
%type <(Ast.Syntax.assertion * Ast.Syntax.assertion)> entailment
%start <Ast.Types.distribution_definitions * Parsed_file_t.parsed_file_ast> main

%{
  open Ast
%}

%%

comment:
  | COMMENT
    {}
  | comment EOL
    {}

eol:
  | EOL
    {}
  | EOL eol
    {}

separator:
  | MOD eol
    {}
  | MOD eol comment
    {}

var_annotation:
  | { VarProgram }
  | "@universal" { VarUniversal }
  | "@prob" { VarProbability }
  | "@size" { VarSize }

variables_types:
  | separator
    { [] }
  | id = IDENTIFIER ":" t = syntax_type an = var_annotation eol rest = variables_types
    { (id, { var_type = t; qualifier = an }) :: rest }

distribution_definitions:
  | separator
    { [] }
  | id = IDENTIFIER ":=" mu = distribution eol rest = distribution_definitions
    { (id, mu) :: rest }

assertion_definitions:
  | separator
    { [] }
  | id = IDENTIFIER ":=" p = assertion rest = assertion_definitions
    { (id, p) :: rest }

entailment:
  | p = assertion "|-" q = assertion
    { (p, q) }
  | p = assertion "|-" eol q = assertion
    { (p, q) }

file:
  | comment vt = variables_types dd = distribution_definitions ad = assertion_definitions pq = entailment
    { let (p, q) = pq in (dd, { ast_variables_types = vt; ast_assertion_definitions = ad; ast_p = p; ast_q = q}) }

main:
  | eol res = file EOF
    { res }
  | res = file EOF
    { res }

%%
