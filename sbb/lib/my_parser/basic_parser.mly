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

/* precedences, loosest to tightest.

   TIMES is kept looser than AND (matching the pre-existing table) because
   both tokens are shared with the `assertion` grammar (`*` and `/\`) --
   changing their relative order here would silently change how `p1 * p2 /\
   p3` groups at the assertion level, not just at the expr level.

   Ternary binds tighter than every other operator (matching the historical
   behavior of the separate aexpr grammar, where TernaryOp was the only
   3-operand aexpr production and so implicitly captured the innermost
   sub-expression first) -- e.g. `m0 + e ? r1 : r0` parses as
   `m0 + (e ? r1 : r0)`, not `(m0 + e) ? r1 : r0`.

   XOR and MOD must bind tighter than comparisons (like PLUS/MINUS) so that
   e.g. `c = k ^ m` parses as `c = (k ^ m)` and `c = (k + m) % 32` parses as
   `c = ((k + m) % 32)`, matching every existing test input that writes an
   equality of a program variable against such an expression. TIMES is kept
   at its own (looser) level rather than joining MOD there, since TIMES --
   unlike MOD -- is shared with the `assertion` grammar (see above); no
   existing input relies on TIMES's precedence relative to comparisons at
   the expr level (every arithmetic use of `*` in the corpus is already
   fully parenthesized). */

%left OR
%left TIMES
%left AND
%nonassoc EQUAL NOTEQUAL LESSOREQUAL LANGLE GREATEROREQUAL RANGLE
%left PLUS MINUS MOD XOR
%left COMMA
%right QUESTIONMARK COLON
%nonassoc NO_INDEX

%type <(Syntax.syntax_expr)> expr
%type <(Syntax.distribution)> distribution
%type <(Syntax.indexed_expr)> indexed_expr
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

expr:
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
  | LPAREN e = expr RPAREN
    { e }
  | a1 = expr PLUS a2 = expr
    { Syntax.Binop (Syntax.Plus, a1, a2) }
  | a1 = expr MINUS a2 = expr
    { Syntax.Binop (Syntax.Minus, a1, a2) }
  | a1 = expr TIMES a2 = expr
    { Syntax.Binop (Syntax.Times, a1, a2) }
  | a1 = expr AND a2 = expr
    { Syntax.Binop (Syntax.And, a1, a2) }
  | a1 = expr OR a2 = expr
    { Syntax.Binop (Syntax.Or, a1, a2) }
  | a1 = expr XOR a2 = expr
    { Syntax.Binop (Syntax.Xor, a1, a2) }
  | a1 = expr MOD a2 = expr
    { Syntax.Binop (Syntax.Mod, a1, a2) }
  | a1 = expr EQUAL a2 = expr
    { Syntax.Binop (Syntax.Equal, a1, a2) }
  | a1 = expr NOTEQUAL a2 = expr
    { Syntax.Binop (Syntax.NotEqual, a1, a2) }
  | a1 = expr LESSOREQUAL a2 = expr
    { Syntax.Binop (Syntax.LessOrEqual, a1, a2) }
  | a1 = expr "<" a2 = expr
    { Syntax.Binop (Syntax.LessThan, a1, a2) }
  | a1 = expr GREATEROREQUAL a2 = expr
    { Syntax.Binop (Syntax.GreaterOrEqual, a1, a2) }
  | a1 = expr ">" a2 = expr
    { Syntax.Binop (Syntax.GreaterThan, a1, a2) }
  | a1 = expr "," a2 = expr
    { Syntax.Binop (Syntax.Comma, a1, a2) }
  | FST "(" a = expr ")"
    { Syntax.Unop (Syntax.First, a) }
  | SND "(" a = expr ")"
    { Syntax.Unop (Syntax.Second, a) }
  | a1 = expr QUESTIONMARK a2 = expr COLON a3 = expr
    { Syntax.TernaryOp (a1, a2, a3) }
  | MARGINALS "(" mu = distribution ")" "[" idx = INT "]" EQUAL mu2 = distribution
    { Syntax.MarginalEq (mu, [idx], mu2) }

%public distribution:
  | "Ber" "(" p = FLOAT ")"
    { Syntax.BernoulliF p }
  | "Ber" "(" x = identifier ")"
    { Syntax.BernoulliI x }
  | "U" "(" n = INT ")"
    { Syntax.Uniform (Syntax.BConst n) }
  | "U" "(" n = identifier ")"
    { Syntax.Uniform (Syntax.BVar n) }
  | id = identifier
    { Syntax.Id id }

%public syntax_type_base:
  | BOOL_T
    { Syntax.Boolean }
  | INT_T
    { Syntax.Integer }
  | INT_T "[" n = INT "]"
    { Syntax.IntegerBounded (Syntax.BConst n) }
  | INT_T "[" n = identifier "]"
    { Syntax.IntegerBounded (Syntax.BVar n) }
  | REAL_T
    { Syntax.Real }
  | t1 = syntax_type_base "," t2 = syntax_type_base
    { Syntax.Pair (t1, t2) }
  | "(" t = syntax_type_base ")"
    { t }

%public syntax_type:
  | syntax_type_base
    { Syntax.Basic $1 }
  | DISTR_T "(" t = syntax_type_base ")"
    { Syntax.Distribution t }

/* The world index `{i}` of an expression. It is optional and defaults to 1.

   Leaving it out is ambiguous inside a relational assertion `|_ ... _|`: in
   `|_ x = y _|`, after `x` the parser cannot tell whether `=` is the
   cross-world comparison (reduce the empty index, then `indexed_expr EQUAL
   indexed_expr`) or an expression-level equality (shift into `expr EQUAL
   expr`). NO_INDEX is the tightest precedence, so the empty index always wins:
   a comparison/`/\`/`\/` under `|_ _|` is always the cross-world one, even
   when parenthesized, and `|_ x = y _|` means `x{1} = y{1}`. The price is
   that a boolean expression can no longer be an operand of a cross-world
   comparison: `|_ (x = y){1} = b{2} _|` is a parse error, because `(x = y)`
   is read as a parenthesized cross-world comparison. Arithmetic operands are
   unaffected (`|_ (x + y){1} = z{2} _|`), since `+` is not a possible
   continuation of an indexed operand. */
index:
  | "{" i = INT "}"
    { i }

(* Newlines are allowed after the dot of a quantifier or a conditioning. *)
opt_newlines:
  | { () }
  | EOL opt_newlines
    { () }

opt_index:
  | %prec NO_INDEX
    { 1 }
  | i = index
    { i }

indexed_expr:
  | e = expr i = opt_index
    { (e, i) }

indexed_bexpr:
  | LPAREN e = indexed_bexpr RPAREN
    { e }
  | indexed_expr EQUAL indexed_expr
    { Syntax.Comparison (Syntax.Equal, $1, $3) }
  | indexed_expr NOTEQUAL indexed_expr
    { Syntax.Comparison (Syntax.NotEqual, $1, $3) }
  | indexed_expr LESSOREQUAL indexed_expr
    { Syntax.Comparison (Syntax.LessOrEqual, $1, $3) }
  | a1 = indexed_expr "<" a2 = indexed_expr
    { Syntax.Comparison (Syntax.LessThan, a1, a2) }
  | indexed_expr GREATEROREQUAL indexed_expr
    { Syntax.Comparison (Syntax.GreaterOrEqual, $1, $3) }
  | indexed_expr ">" indexed_expr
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
  | "[" b = expr "]"
    { Syntax.Pure b }
  | p = assertion AND q = assertion
    { Syntax.And [p; q] }
  | p = assertion TIMES q = assertion
    { Syntax.Star [p; q] }
  | EXISTS x = IDENTIFIER ":" t = syntax_type "." opt_newlines p = assertion
    { Syntax.Exist (x, t, p) }
  | "(" ei = indexed_expr TILDE mu = distribution ")"
    { Syntax.Dist (ei, mu) }
  | "|" b = expr i = opt_index "|"
    { Syntax.Sure (b, i) }
  | "C" mu = distribution "->" v = identifier "." opt_newlines p = assertion
    { Syntax.Conditioning (mu, v, p) }
  | "|_" bi = indexed_bexpr "_|"
    { Syntax.Relational bi }
  | OWN "(" ei = indexed_expr ")"
    { Syntax.Own ei }

%%
