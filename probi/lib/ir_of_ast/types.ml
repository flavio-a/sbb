(** Utilities to convert AST types to IR types *)

open Ir.Types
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

let convert_var_qualifier (q : Ast.Types.syntax_qualifier) : var_qualifier =
  match q with
  | Ast.Types.VarProgram -> VarProgram
  | Ast.Types.VarUniversal -> VarUniversal

let convert_annotated_var_type
    ({ var_type; qualifier } : Ast.Types.annotated_var_type) :
    annotated_var_type =
  {
    var_type = convert_var_type var_type;
    qualifier = convert_var_qualifier qualifier;
  }

let convert_variables_types : Ast.Types.variables_types -> variables_types =
  List.Assoc.map ~f:convert_annotated_var_type
