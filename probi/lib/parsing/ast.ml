(* Identifiers *)
type identifier = string

(* Arithmetic expressions *)
type aexpr =
  | Id of identifier
  | Val of int
  | Plus of aexpr * aexpr
  | Minus of aexpr * aexpr
  | Times of aexpr * aexpr

(* Comparison operators between arithmetic expressions *)
type aexpr_comp_ops =
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan

(* Boolean expressions *)
type bexpr =
  | Comparison of aexpr_comp_ops * aexpr * aexpr
  | BAnd of bexpr * bexpr
  | BOr of bexpr * bexpr

(* Distributions *)
type distribution =
  | BernoulliF of float
  | BernoulliI of identifier
  | Uniform of int
  | Id of identifier

type var_type = Boolean | Integer | Real | Distribution of var_type

type indexed_aexpr = aexpr * int

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr = 
  | Comparison of aexpr_comp_ops * indexed_aexpr * indexed_aexpr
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