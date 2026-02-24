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

(** Qualifier for variables

    - VarProgram describes program variables
    - VarUniversal describes universally quantified variables. The expr
      constrains the universe of the variable *)
type var_qualifier =
  | VarProgram
  | VarUniversal
  | VarExistential
  | VarConditioning
  | VarSelfConstraint

val equal_var_qualifier : var_qualifier -> var_qualifier -> bool
val pp_var_qualifier : Format.formatter -> var_qualifier -> unit
val show_var_qualifier : var_qualifier -> string

type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }

val equal_annotated_var_type : annotated_var_type -> annotated_var_type -> bool
val pp_annotated_var_type : Format.formatter -> annotated_var_type -> unit
val show_annotated_var_type : annotated_var_type -> string

type annotated_identifier = {
  id : identifier;
  idx : int option;
  tau : annotated_var_type;
}

val equal_annotated_identifier :
  annotated_identifier -> annotated_identifier -> bool

val pp_annotated_identifier : Format.formatter -> annotated_identifier -> unit
val show_annotated_identifier : annotated_identifier -> string

type 'a definitions = (identifier, 'a) Base.List.Assoc.t

val get_basic_type : var_type -> basic_var_type option
(** Gets the basic_var_type from a TBasic var_type, or None if the type is a
    distribution *)

val is_program_variable_type : annotated_var_type -> bool
val get_identifier_idx : int option -> int
val is_universal_variable : annotated_var_type -> bool

val pair_to_list_types : basic_var_type -> basic_var_type list
(** Given a type, flattens it's pair structure in a list, preserving order *)
