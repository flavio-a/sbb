type identifier = string [@@deriving eq, show]
(** Identifiers *)

(** Unary operators between arithmetic expressions *)
type aexpr_un_op = First | Second [@@deriving eq, show]

(** Binary operators between arithmetic expressions *)
type aexpr_bin_op = Plus | Minus | Times | And | Or | Xor | Mod | Comma
[@@deriving eq, show]

(** Arithmetic expressions *)
type aexpr =
  | Id of identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of aexpr_un_op * aexpr
  | Binop of aexpr_bin_op * aexpr * aexpr
  | TernaryOp of aexpr * aexpr * aexpr
[@@deriving eq, show]

(** Comparison operators between arithmetic expressions *)
type aexpr_comp_op =
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan
[@@deriving eq, show]

(** Distributions *)
type distribution =
  | BernoulliF of float
  | BernoulliI of identifier
  | Uniform of int
  | Id of identifier
[@@deriving eq, show]

(** Boolean expressions *)
type bexpr =
  | BTrue
  | Comparison of aexpr_comp_op * aexpr * aexpr
  | BAnd of bexpr * bexpr
  | BOr of bexpr * bexpr
  | BMarginalEq of distribution * int list * distribution
[@@deriving eq, show]

type syntax_basic_type =
  | Boolean
  | Integer
  | IntegerBounded of int
  | Real
  | Pair of syntax_basic_type * syntax_basic_type
[@@deriving eq, show]

type syntax_type =
  | Basic of syntax_basic_type
  | Distribution of syntax_basic_type
[@@deriving eq, show]

type indexed_aexpr = aexpr * int [@@deriving eq]

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr =
  | Comparison of aexpr_comp_op * indexed_aexpr * indexed_aexpr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr
[@@deriving eq]

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * syntax_type * assertion
  | Dist of indexed_aexpr * distribution
  | Sure of bexpr * int
  | Conditioning of distribution * identifier * assertion
  | Relational of indexed_bexpr
  | Own of indexed_aexpr
[@@deriving eq]
