type identifier = string [@@deriving eq, show]
(** Identifiers *)

(** Unary operators between expressions *)
type syntax_expr_un_op = First | Second [@@deriving eq, show]

(** Binary operators between expressions (arithmetic, boolean and comparison) *)
type syntax_expr_bin_op =
  | Plus
  | Minus
  | Times
  | And
  | Or
  | Xor
  | Mod
  | Comma
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan
[@@deriving eq, show]

(** Bound of a bounded integer type or of a uniform distribution. The parser
    only produces [BConst] for now. *)
type int_bound = BConst of int | BVar of string [@@deriving eq, show]

(** Distributions *)
type distribution =
  | BernoulliF of float
  | BernoulliI of identifier
  | Uniform of int_bound
  | Id of identifier
[@@deriving eq, show]

(** Expressions: arithmetic and boolean expressions can be nested arbitrarily.

    Named [syntax_expr] (rather than [expr]) to avoid colliding with
    [Ir.Expr.expr] in scopes that open both modules unqualified. *)
type syntax_expr =
  | Id of identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of syntax_expr_un_op * syntax_expr
  | Binop of syntax_expr_bin_op * syntax_expr * syntax_expr
  | TernaryOp of syntax_expr * syntax_expr * syntax_expr
  | MarginalEq of distribution * int list * distribution
[@@deriving eq, show]

type syntax_basic_type =
  | Boolean
  | Integer
  | IntegerBounded of int_bound
  | Real
  | Pair of syntax_basic_type * syntax_basic_type
[@@deriving eq, show]

type syntax_type =
  | Basic of syntax_basic_type
  | Distribution of syntax_basic_type
[@@deriving eq, show]

type indexed_expr = syntax_expr * int [@@deriving eq]

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr =
  | Comparison of syntax_expr_bin_op * indexed_expr * indexed_expr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr
[@@deriving eq]

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of syntax_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * syntax_type * assertion
  | Dist of indexed_expr * distribution
  | Sure of syntax_expr * int
  | Conditioning of distribution * identifier * assertion
  | Relational of indexed_bexpr
  | Own of indexed_expr
[@@deriving eq]
