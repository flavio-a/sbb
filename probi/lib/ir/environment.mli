(** Environment for IR

    The main difference is that a universally quantified variable in the
    environment carries around a constraint, expressed as a (boolean) expr. *)

(** Qualifier for variables in the environment. Similar to [Expr.var_qualifier]:
    - VarUniversal describes universally quantified variables. The expr
      constrains the universe of the variable
    - VarSelfConstraint is used to reference a variable inside its own universal
      constraint *)
type env_var_qualifier =
  | EnvVarProgram
  | EnvVarUniversal of Expr.typed_expr
  | EnvVarExistential
  | EnvVarConditioning
  | EnvVarSelfConstraint
[@@deriving eq, show]

and env_var_type = { var_type : Types.var_type; qualifier : env_var_qualifier }
[@@deriving eq, show]

type variables_environment = env_var_type Types.definitions

val env_to_var_type : env_var_type -> Types.annotated_var_type
val is_program_variable_type : env_var_type -> bool
val is_program_variable : variables_environment -> string -> bool
