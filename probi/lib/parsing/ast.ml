(* Identifiers *)
type identifier = string

(* Arithmetic expressions *)
type aexpr =
  | Id of identifier
  | Val of int
  | Plus of aexpr * aexpr
  | Minus of aexpr * aexpr
  | Times of aexpr * aexpr

(* Boolean expressions *)
type bexpr =
  | Equal of aexpr * aexpr
  | NotEqual of aexpr * aexpr
  | LessOrEqual of aexpr * aexpr
  | LessThan of aexpr * aexpr
  | GreaterOrEqual of aexpr * aexpr
  | GreaterThan of aexpr * aexpr
  | BAnd of bexpr * bexpr
  | BOr of bexpr * bexpr

(* Distributions *)
type distribution =
  | BernoulliF of float
  | BernoulliI of identifier
  | Uniform of int
  | Id of identifier

type var_type = Boolean | Integer | Float | Distribution of var_type

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of bexpr
  | And of assertion * assertion
  | Star of assertion * assertion
  | Exist of string * var_type * assertion
  | Dist of aexpr * int * distribution
  | Sure of bexpr * int
  | Conditioning of distribution * identifier * assertion
