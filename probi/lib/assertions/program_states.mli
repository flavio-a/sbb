type value = BooleanV of bool | IntegerV of int | RealV of float

val equal_value : value -> value -> bool
val value_of_sexp : Base.Sexp.t -> value
val sexp_of_value : value -> Base.Sexp.t
val pp_value : Format.formatter -> value -> unit
val compare_value : value -> value -> int