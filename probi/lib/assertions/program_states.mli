type value = BooleanV of bool | IntegerV of int | RealV of float
[@@deriving show, eq, ord, sexp]
