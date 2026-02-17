type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show, eq, ord, sexp]
