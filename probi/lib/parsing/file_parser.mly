%token COMMENT
%token DEFINED ":="
%token SECTIONEND "%"
%token ENTAILS "|-"
%token VAR_UNIVERSAL "@universal"

%type <Assertions.Types.variables_types> variables_types
%type <Assertions.Types.distribution_definitions> distribution_definitions
%type <Assertions.Types.assertion_definitions> assertion_definitions
%type <(Syntax.assertion * Syntax.assertion)> entailment
%start <Assertions.Types.distribution_definitions * Parsed_file.parsed_file> main

%{
  open Assertions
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
  | SECTIONEND eol
    {}
  | SECTIONEND eol comment
    {}

var_annotation:
  | { VarProgram }
  | "@universal" { VarUniversal }

variables_types:
  | separator
    { [] }
  | id = IDENTIFIER ":" t = var_type an = var_annotation eol rest = variables_types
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
    { let (p, q) = pq in (dd, { variables_types = vt; assertion_definitions = ad; p = p; q = q}) }

main:
  | eol res = file EOF
    { res }
  | res = file EOF
    { res }

%%
