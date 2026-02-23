(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

type identifier = string
(** Identifiers *)

val equal_identifier : identifier -> identifier -> bool
val pp_identifier : Format.formatter -> identifier -> unit
val show_identifier : identifier -> string

type expr_un_op = Not | First | Second

val equal_expr_un_op : expr_un_op -> expr_un_op -> bool
val pp_expr_un_op : Format.formatter -> expr_un_op -> unit
val show_expr_un_op : expr_un_op -> string

type expr_bin_op =
  | Plus
  | Minus
  | Times
  | And
  | Or
  | Xor
  | Mod
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan
  | Comma

val equal_expr_bin_op : expr_bin_op -> expr_bin_op -> bool
val pp_expr_bin_op : Format.formatter -> expr_bin_op -> unit
val show_expr_bin_op : expr_bin_op -> string

(** Qualifier for variables

    - VarProgram describes program variables
    - VarUniversal describes universally quantified variables. The bexpr
      constrains the universe of the variable
    - VarSelfConstraint is used to reference a variable inside its own universal
      constraint *)
type var_qualifier =
  | VarProgram
  | VarUniversal of typed_expr
  | VarExistential
  | VarConditioning
  | VarSelfConstraint

and annotated_var_type = {
  var_type : Types.var_type;
  qualifier : var_qualifier;
}

and annotated_identifier = {
  id : identifier;
  idx : int option;
  tau : annotated_var_type;
}

and expr =
  | Id of annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * typed_expr
  | Binop of expr_bin_op * typed_expr * typed_expr
  | TernaryOp of typed_expr * typed_expr * typed_expr

and typed_expr = { expr : expr; tau : Types.basic_var_type }

val equal_var_qualifier : var_qualifier -> var_qualifier -> bool
val equal_annotated_var_type : annotated_var_type -> annotated_var_type -> bool

val equal_annotated_identifier :
  annotated_identifier -> annotated_identifier -> bool

val equal_expr : expr -> expr -> bool
val equal_typed_expr : typed_expr -> typed_expr -> bool
val pp_var_qualifier : Format.formatter -> var_qualifier -> unit
val show_var_qualifier : var_qualifier -> string
val pp_annotated_var_type : Format.formatter -> annotated_var_type -> unit
val show_annotated_var_type : annotated_var_type -> string
val pp_annotated_identifier : Format.formatter -> annotated_identifier -> unit
val show_annotated_identifier : annotated_identifier -> string
val pp_expr : Format.formatter -> expr -> unit
val show_expr : expr -> string
val pp_typed_expr : Format.formatter -> typed_expr -> unit
val show_typed_expr : typed_expr -> string

type 'a definitions = (identifier, 'a) Base.List.Assoc.t
type variables_types = annotated_var_type definitions

val is_program_variable_type : annotated_var_type -> bool
val is_program_variable : variables_types -> string -> bool
val get_identifier_idx : int option -> int
val is_universal_variable : annotated_var_type -> bool
val get_universal_variables : variables_types -> variables_types
