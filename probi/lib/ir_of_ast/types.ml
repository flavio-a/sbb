(** Utilities to convert AST types to IR types *)

open Ir.Types
open Ir.Expr
open Ir.Environemnt
open! Base

let rec convert_basic_var_type (tau : Ast.Types.syntax_basic_type) :
    basic_var_type =
  match tau with
  | Ast.Syntax.Boolean -> TBoolean
  | Ast.Syntax.Integer -> TInteger
  | Ast.Syntax.Real -> TReal
  | Ast.Syntax.Pair (tau1, tau2) ->
      TPair (convert_basic_var_type tau1, convert_basic_var_type tau2)

let convert_var_type (tau : Ast.Types.syntax_type) : var_type =
  match tau with
  | Ast.Syntax.Basic t -> TBasic (convert_basic_var_type t)
  | Ast.Syntax.Distribution t -> TDistribution (convert_basic_var_type t)

let convert_env_var_type
    ((var_name, { var_type; qualifier }) :
      identifier * Ast.Types.annotated_var_type) : identifier * env_var_type =
  let var_type = convert_var_type var_type in
  let wrap_bool expr = { expr; tau = TBoolean } in
  (match qualifier with
    | Ast.Types.VarProgram -> EnvVarProgram
    | Ast.Types.VarUniversal -> EnvVarUniversal (ValB true |> wrap_bool)
    | Ast.Types.VarProbability ->
        if equal_var_type var_type (TBasic TReal) then
          let e_real expr : typed_expr = { expr; tau = TReal } in
          let var_real : annotated_identifier =
            {
              id = var_name;
              tau = { var_type = TBasic TReal; qualifier = VarSelfConstraint };
              idx = None;
            }
          in

          EnvVarUniversal
            (Binop
               ( And,
                 Binop (LessOrEqual, e_real (Id var_real), e_real (ValR 1.0))
                 |> wrap_bool,
                 Binop (LessOrEqual, e_real (ValR 0.0), e_real (Id var_real))
                 |> wrap_bool )
            |> wrap_bool)
        else failwith "AAAAAA")
  |> fun qualifier -> (var_name, { var_type; qualifier })

let convert_variables_types : Ast.Types.variables_types -> variables_environment
    =
  List.map ~f:convert_env_var_type
