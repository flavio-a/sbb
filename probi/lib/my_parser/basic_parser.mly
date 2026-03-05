%token <int> INT
%token <float> FLOAT
%token <string> IDENTIFIER
%token PLUS MINUS TIMES XOR MOD
%token EQUAL NOTEQUAL
%token LANGLE "<"
%token RANGLE ">"
%token LESSOREQUAL GREATEROREQUAL
%token AND OR

%token LPAREN "("
%token RPAREN ")"
%token LBRACKET "["
%token RBRACKET "]"
%token LBRACE "{"
%token RBRACE "}"
%token LFLOOR "|_"
%token RFLOOR "_|"
%token EXISTS
%token CONDITION "C"
%token DOT "."
%token COLON ":"
%token COMMA ","
%token QUESTIONMARK "?"
%token TILDE "~"
// %token TAKES "<-"
%token PUTS "->"
%token ALMOSTSURE "|"
%token OWN

%token TRUE FALSE
%token FST SND
%token MARGINALS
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
%nonassoc EQUAL NOTEQUAL
%nonassoc LESSOREQUAL GREATEROREQUAL
%nonassoc LANGLE RANGLE
%left PLUS MINUS
%left COMMA

%type <(Syntax.aexpr)> aexpr
%type <(Syntax.bexpr)> bexpr
%type <(Syntax.distribution)> distribution
%type <(Syntax.indexed_aexpr)> indexed_aexpr
%type <(Syntax.syntax_type)> syntax_type
%type <(Syntax.assertion)> assertion

// %start assertion

%{
  (* open Assertions *)
%}

%%

identifier:
  | id = IDENTIFIER
    { id }

aexpr:
  | id = identifier
    { Syntax.Id id }
  | v = INT
    { Syntax.ValI v }
  | v = FLOAT
    { Syntax.ValR v }
  | TRUE
    { Syntax.ValB true }
  | FALSE
    { Syntax.ValB false }
  | LPAREN e = aexpr RPAREN
    { e }
  | aexpr PLUS aexpr
    { Syntax.Binop (Syntax.Plus, $1, $3) }
  | aexpr MINUS aexpr
    { Syntax.Binop (Syntax.Minus, $1, $3) }
  | a1 = aexpr TIMES a2 = aexpr
    { Syntax.Binop (Syntax.Times, a1, a2) }
  | a1 = aexpr AND a2 = aexpr
    { Syntax.Binop (Syntax.And, a1, a2) }
  | a1 = aexpr OR a2 = aexpr
    { Syntax.Binop (Syntax.Or, a1, a2) }
  | a1 = aexpr XOR a2 = aexpr
    { Syntax.Binop (Syntax.Xor, a1, a2) }
  | a1 = aexpr MOD a2 = aexpr
    { Syntax.Binop (Syntax.Mod, a1, a2) }
  | "(" a1 = aexpr "," a2 = aexpr ")"
    { Syntax.Binop (Syntax.Comma, a1, a2) }
  | FST "(" a = aexpr ")"
    { Syntax.Unop (Syntax.First, a) }
  | SND "(" a = aexpr ")"
    { Syntax.Unop (Syntax.Second, a) }
  | a1 = aexpr QUESTIONMARK a2 = aexpr COLON a3 = aexpr
    { Syntax.TernaryOp (a1, a2, a3) }

%public distribution:
  | "Ber" "(" p = FLOAT ")"
    { Syntax.BernoulliF p }
  | "Ber" "(" x = identifier ")"
    { Syntax.BernoulliI x }
  | "U" "(" n = INT ")"
    { Syntax.Uniform n }
  | id = identifier
    { Syntax.Id id }

bexpr:
  | TRUE
    { Syntax.BTrue }
  | LPAREN e = bexpr RPAREN
    { e }
  | aexpr EQUAL aexpr
    { Syntax.Comparison (Syntax.Equal, $1, $3) }
  | aexpr NOTEQUAL aexpr
    { Syntax.Comparison (Syntax.NotEqual, $1, $3) }
  | aexpr LESSOREQUAL aexpr
    { Syntax.Comparison (Syntax.LessOrEqual, $1, $3) }
  | a1 = aexpr "<" a2 = aexpr
    { Syntax.Comparison (Syntax.LessThan, a1, a2) }
  | aexpr GREATEROREQUAL aexpr
    { Syntax.Comparison (Syntax.GreaterOrEqual, $1, $3) }
  | aexpr ">" aexpr
    { Syntax.Comparison (Syntax.GreaterThan, $1, $3) }
  | bexpr AND bexpr
    { Syntax.BAnd ($1, $3) }
  | bexpr OR bexpr
    { Syntax.BOr ($1, $3) }
  | MARGINALS "(" mu = distribution ")" "[" idx = INT "]" EQUAL mu2 = distribution
    { Syntax.BMarginalEq (mu, [idx], mu2) }

%public syntax_type_base:
  | BOOL_T
    { Syntax.Boolean }
  | INT_T
    { Syntax.Integer }
  | INT_T "[" n = INT "]"
    { Syntax.IntegerBounded n }
  | REAL_T
    { Syntax.Real }
  | t1 = syntax_type_base COMMA t2 = syntax_type_base
    { Syntax.Pair (t1, t2) }

%public syntax_type:
  | syntax_type_base
    { Syntax.Basic $1 }
  | DISTR_T "(" t = syntax_type_base ")"
    { Syntax.Distribution t }

index:
  | "{" i = INT "}"
    { i }

indexed_aexpr:
  | e = aexpr i = index
    { (e, i) }

indexed_bexpr:
  | LPAREN e = indexed_bexpr RPAREN
    { e }
  | indexed_aexpr EQUAL indexed_aexpr
    { Syntax.Comparison (Syntax.Equal, $1, $3) }
  | indexed_aexpr NOTEQUAL indexed_aexpr
    { Syntax.Comparison (Syntax.NotEqual, $1, $3) }
  | indexed_aexpr LESSOREQUAL indexed_aexpr
    { Syntax.Comparison (Syntax.LessOrEqual, $1, $3) }
  | a1 = indexed_aexpr "<" a2 = indexed_aexpr
    { Syntax.Comparison (Syntax.LessThan, a1, a2) }
  | indexed_aexpr GREATEROREQUAL indexed_aexpr
    { Syntax.Comparison (Syntax.GreaterOrEqual, $1, $3) }
  | indexed_aexpr ">" indexed_aexpr
    { Syntax.Comparison (Syntax.GreaterThan, $1, $3) }
  | indexed_bexpr AND indexed_bexpr
    { Syntax.BAnd ($1, $3) }
  | indexed_bexpr OR indexed_bexpr
    { Syntax.BOr ($1, $3) }

%public assertion:
  | p = assertion EOL
    { p }
  | LPAREN p = assertion RPAREN
    { p }
  | p = identifier
    { Syntax.Id p }
  | "[" b = bexpr "]"
    { Syntax.Pure b }
  | p = assertion AND q = assertion
    { Syntax.And [p; q] }
  | p = assertion TIMES q = assertion
    { Syntax.Star [p; q] }
  | EXISTS x = IDENTIFIER ":" t = syntax_type "." p = assertion
    { Syntax.Exist (x, t, p) }
  | "(" ei = indexed_aexpr TILDE mu = distribution ")"
    { Syntax.Dist (ei, mu) }
  | "|" b = bexpr i = index "|"
    { Syntax.Sure (b, i) }
  | "C" mu = distribution "->" v = identifier "." p = assertion
    { Syntax.Conditioning (mu, v, p) }
  | "|_" bi = indexed_bexpr "_|"
    { Syntax.Relational bi }
  | OWN "(" ei = indexed_aexpr ")"
    { Syntax.Own ei }

%%
