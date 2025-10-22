%token <int> INT
%token <float> PROB
%token <string> IDENTIFIER
%token PLUS MINUS TIMES
%token EQUAL NOTEQUAL
%token LANGLE "<"
%token RANGLE ">"
%token LESSOREQUAL GREATEROREQUAL
%token AND OR

%token LPAREN "("
%token RPAREN ")"
%token LBRACKET "["
%token RBRACKET "]"
%token LFLOOR "|_"
%token RFLOOR "_|"
%token EXISTS
%token CONDITION "C"
%token DOT "."
%token COLON ":"
%token TILDE "~"
%token TAKES "<-"
%token PUTS "->"
%token ALMOSTSURE "|"

%token BERNOULLI "Ber"
%token UNIFORM "U"

%token BOOL_T
%token INT_T
%token REAL_T
%token DISTR_T

%token EOL
%token EOF

/* precedences */

%nonassoc DOT
%left OR
%left TIMES
%left AND
// %nonassoc EQUAL NOTEQUAL
// %nonassoc LESSOREQUAL GREATEROREQUAL
%nonassoc LANGLE RANGLE
%left PLUS MINUS

%type <(Ast.aexpr)> aexpr
%type <(Ast.bexpr)> bexpr
%type <(Ast.distribution)> distribution
%type <(Ast.indexed_aexpr)> indexed_aexpr
%type <(Ast.assertion)> assertion

// %start assertion

%{
  (* open Ast *)
%}

%%

identifier:
  | id = IDENTIFIER
    { id }

aexpr:
  | id = identifier
    { Ast.Id id }
  | v = INT
    { Ast.Val v }
  | LPAREN e = aexpr RPAREN
    { e }
  | aexpr PLUS aexpr
    { Ast.Plus ($1, $3) }
  | aexpr MINUS aexpr
    { Ast.Minus ($1, $3) }
  | a1 = aexpr TIMES a2 = aexpr
    { Ast.Times (a1, a2) }

bexpr:
  | LPAREN e = bexpr RPAREN
    { e }
  | aexpr EQUAL aexpr
    { Ast.Comparison (Ast.Equal, $1, $3) }
  | aexpr NOTEQUAL aexpr
    { Ast.Comparison (Ast.NotEqual, $1, $3) }
  | aexpr LESSOREQUAL aexpr
    { Ast.Comparison (Ast.LessOrEqual, $1, $3) }
  | a1 = aexpr "<" a2 = aexpr
    { Ast.Comparison (Ast.LessThan, a1, a2) }
  | aexpr GREATEROREQUAL aexpr
    { Ast.Comparison (Ast.GreaterOrEqual, $1, $3) }
  | aexpr ">" aexpr
    { Ast.Comparison (Ast.GreaterThan, $1, $3) }
  | bexpr AND bexpr
    { Ast.BAnd ($1, $3) }
  | bexpr OR bexpr
    { Ast.BOr ($1, $3) }

%public distribution:
  | "Ber" "(" p = PROB ")"
    { Ast.BernoulliF p }
  | "Ber" "(" x = identifier ")"
    { Ast.BernoulliI x }
  | "U" "(" n = INT ")"
    { Ast.Uniform n }
  | id = identifier
    { Ast.Id id }

%public var_type:
  | BOOL_T
    { Ast.Boolean }
  | INT_T
    { Ast.Integer }
  | REAL_T
    { Ast.Real }
  | DISTR_T "(" t = var_type ")"
    { Ast.Distribution t }

index:
  | "<" i = INT ">"
    { i }

indexed_aexpr:
  | e = aexpr i = index
    { (e, i) }

indexed_bexpr:
  | LPAREN e = indexed_bexpr RPAREN
    { e }
  | indexed_aexpr EQUAL indexed_aexpr
    { Ast.Comparison (Ast.Equal, $1, $3) }
  | indexed_aexpr NOTEQUAL indexed_aexpr
    { Ast.Comparison (Ast.NotEqual, $1, $3) }
  | indexed_aexpr LESSOREQUAL indexed_aexpr
    { Ast.Comparison (Ast.LessOrEqual, $1, $3) }
  | a1 = indexed_aexpr "<" a2 = indexed_aexpr
    { Ast.Comparison (Ast.LessThan, a1, a2) }
  | indexed_aexpr GREATEROREQUAL indexed_aexpr
    { Ast.Comparison (Ast.GreaterOrEqual, $1, $3) }
  | indexed_aexpr ">" indexed_aexpr
    { Ast.Comparison (Ast.GreaterThan, $1, $3) }
  | indexed_bexpr AND indexed_bexpr
    { Ast.BAnd ($1, $3) }
  | indexed_bexpr OR indexed_bexpr
    { Ast.BOr ($1, $3) }

%public assertion:
  | LPAREN p = assertion RPAREN
    { p }
  | p = identifier
    { Ast.Id p }
  | LBRACKET b = bexpr RBRACKET
    { Ast.Pure b }
  | p = assertion AND q = assertion
    { Ast.And [p; q] }
  | p = assertion TIMES q = assertion
    { Ast.Star [p; q] }
  | EXISTS x = IDENTIFIER ":" t = var_type "." p = assertion
    { Ast.Exist (x, t, p) }
  | "(" ei = indexed_aexpr TILDE mu = distribution ")"
    { Ast.Dist (ei, mu) }
  | "|" b = bexpr i = index "|"
    { Ast.Sure (b, i) }
  | "C" mu = distribution "->" v = identifier "." p = assertion
    { Ast.Conditioning (mu, v, p) }
  | "|_" bi = indexed_bexpr "_|"
    { Ast.Relational bi }

%%
