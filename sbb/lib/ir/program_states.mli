type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show, eq, ord, sexp]

val is_booleanv : value -> bool option
val get_type : value -> Types.basic_var_type

val flatten_values : value -> value list
(** Given value, unpack all pairs and flattens them in a list *)

val pack_values : Types.basic_var_type -> value list -> value option
(** Given a list of values, pack them in the shape described by the given type.
    Return None if the values don't match the type *)
