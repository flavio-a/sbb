(** Environment for IR

    The main difference is that a universally quantified variable in the
    environment carries around a constraint, expressed as a (boolean) expr. *)

open Types
open Expr
open Base

(** Qualifier for variables in the environment. Similar to [Expr.var_qualifier]:
    - VarUniversal describes universally quantified variables. The expr
      constrains the universe of the variable
    - VarSelfConstraint is used to reference a variable inside its own universal
      constraint *)
type env_var_qualifier =
  | EnvVarProgram
  | EnvVarUniversal of typed_expr
  | EnvVarExistential
  | EnvVarConditioning
  | EnvVarSelfConstraint
[@@deriving eq, show { with_path = false }]

and env_var_type = { var_type : var_type; qualifier : env_var_qualifier }
[@@deriving eq, show { with_path = false }]

type variables_environment = env_var_type definitions

let env_to_var_type (tau : env_var_type) : annotated_var_type =
  (match tau.qualifier with
    | EnvVarProgram -> VarProgram
    | EnvVarUniversal _ -> VarUniversal
    | EnvVarExistential -> VarExistential
    | EnvVarConditioning -> VarConditioning
    | EnvVarSelfConstraint -> VarSelfConstraint)
  |> fun qualifier ->
  ({ var_type = tau.var_type; qualifier } : annotated_var_type)

let is_program_variable_type (tau : env_var_type) : bool =
  equal_env_var_qualifier EnvVarProgram tau.qualifier

let is_program_variable (context : variables_environment) (id : identifier) :
    bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = EnvVarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> raise (Failure ("Unknown variable " ^ id))
