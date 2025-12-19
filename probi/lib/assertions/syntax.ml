(* Identifiers *)
type identifier = string

(* Bionary operators between arithmetic expressions *)
type aexpr_bin_op =
  | Plus
  | Minus
  | Times
  | Xor

(* Arithmetic expressions *)
type aexpr =
  | Id of identifier
  | Val of int
  | Binop of aexpr_bin_op * aexpr * aexpr

(* Comparison operators between arithmetic expressions *)
type aexpr_comp_op =
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan

(* Boolean expressions *)
type bexpr =
  | Comparison of aexpr_comp_op * aexpr * aexpr
  | BAnd of bexpr * bexpr
  | BOr of bexpr * bexpr

(* Distributions *)
type distribution =
  | BernoulliF of float
  | BernoulliI of identifier
  | Uniform of int
  | Id of identifier

type basic_var_type = Boolean | Integer | Real [@@deriving eq]
type var_type = Basic of basic_var_type | Distribution of basic_var_type

type indexed_aexpr = aexpr * int

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr = 
  | Comparison of aexpr_comp_op * indexed_aexpr * indexed_aexpr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Dist of indexed_aexpr * distribution
  | Sure of bexpr * int
  | Conditioning of distribution * identifier * assertion
  | Relational of indexed_bexpr
