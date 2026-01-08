(** OCaml types to store the type of stuff appearing in assertions *)

type basic_var_type = Syntax.basic_var_type
type var_type = Syntax.var_type

type var_qualifier =
  | VarProgram
  | VarUniversal
  | VarExistential
  | VarConditioning
  | VarConstant of Program_states.value
  [@@deriving eq]


type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
type variables_types = (Syntax.identifier * annotated_var_type) list
type distribution_definitions = (Syntax.identifier * Syntax.distribution) list
type assertion_definitions = (Syntax.identifier * Syntax.assertion) list

type distribution_support =
  | Boolean of (bool * bool)
  | IntegerB of int list
  | Integer
  | Real
