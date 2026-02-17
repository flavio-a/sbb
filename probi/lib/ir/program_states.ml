open Base

type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show { with_path = false }, eq, ord, sexp]
