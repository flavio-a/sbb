(** Utilities to convert AST types to IR types *)

open Ir.Expr
open! Base

let convert_basic_var_type (tau : Ast.Types.syntax_basic_type) : basic_var_type
    =
  match tau with
  | Ast.Syntax.Boolean -> TBoolean
  | Ast.Syntax.Integer -> TInteger
  | Ast.Syntax.Real -> TReal

let convert_var_type (tau : Ast.Types.syntax_type) : var_type =
  match tau with
  | Ast.Syntax.Basic t -> TBasic (convert_basic_var_type t)
  | Ast.Syntax.Distribution t -> TDistribution (convert_basic_var_type t)

let convert_annotated_var_type
    ((var_name, { var_type; qualifier }) :
      identifier * Ast.Types.annotated_var_type) :
    identifier * annotated_var_type =
  let var_type = convert_var_type var_type in
  (match qualifier with
    | Ast.Types.VarProgram -> VarProgram
    | Ast.Types.VarUniversal -> VarUniversal BTrue
    | Ast.Types.VarProbability ->
        if equal_var_type var_type (TBasic TReal) then
          let e_real expr : typed_aexpr = { expr; tau = TReal } in
          let var_real : annotated_identifier =
            {
              id = var_name;
              tau = { var_type = TBasic TReal; qualifier = VarSelfConstraint };
            }
          in
          VarUniversal
            (BAnd
               ( Comparison
                   (LessOrEqual, e_real (Id var_real), e_real (ValR 1.0)),
                 Comparison
                   (LessOrEqual, e_real (ValR 0.0), e_real (Id var_real)) ))
        else failwith "AAAAAA")
  |> fun qualifier -> (var_name, { var_type; qualifier })

let convert_variables_types : Ast.Types.variables_types -> variables_types =
  List.map ~f:convert_annotated_var_type
