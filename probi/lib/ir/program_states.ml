open Base

type value = BooleanV of bool | IntegerV of int | RealV of float
[@@deriving show { with_path = false }, eq, ord, sexp]
