type identifier = string

val equal_identifier : identifier -> identifier -> bool
val pp_identifier : Format.formatter -> identifier -> unit
val show_identifier : identifier -> string

type basic_var_type =
  | TBoolean
  | TIntegerBounded of int
  | TInteger
  | TReal
  | TPair of basic_var_type * basic_var_type

val equal_basic_var_type : basic_var_type -> basic_var_type -> bool
val pp_basic_var_type : Format.formatter -> basic_var_type -> unit
val show_basic_var_type : basic_var_type -> string

type var_type = TBasic of basic_var_type | TDistribution of basic_var_type

val equal_var_type : var_type -> var_type -> bool
val pp_var_type : Format.formatter -> var_type -> unit
val show_var_type : var_type -> string

val get_basic_type : var_type -> basic_var_type option
(** Gets the basic_var_type from a TBasic var_type, or None if the type is a
    distribution *)
