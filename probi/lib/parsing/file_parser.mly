%token COMMENT
%token DEFINED ":="
%token SECTIONEND "%"
%token ENTAILS "|-"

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

variables_types:
  | comment
    { [] }
  | id = IDENTIFIER ":" t = var_type eol rest = variables_types
    { (id, t) :: rest }

distribution_definitions:
  | comment
    { [] }
  | id = IDENTIFIER ":=" mu = distribution eol rest = distribution_definitions
    { (id, mu) :: rest }

assertion_definitions:
  | comment
    { [] }
  | id = IDENTIFIER ":=" p = assertion eol rest = assertion_definitions
    { (id, p) :: rest }

entailment:
  | p = assertion "|-" q = assertion 
    { (p, q) }
  | p = assertion eol "|-" eol q = assertion 
    { (p, q) }

file:
  | comment vt = variables_types dd = distribution_definitions ad = assertion_definitions pq = entailment
    { let (p, q) = pq in (dd, { variables_types = vt; assertion_definitions = ad; p = p; q = q}) }

main:
  | eol res = file eol EOF
    { res }
  | eol res = file EOF
    { res }
  | res = file eol EOF
    { res }
  | res = file EOF
    { res }

%%
