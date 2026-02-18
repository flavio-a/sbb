open Types

type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show, eq, ord, sexp]

val get_type : value -> basic_var_type
