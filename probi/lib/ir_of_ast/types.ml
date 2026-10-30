(** Utilities to convert AST types to IR types *)

open Ir.Types
open Ir.Expr
open Base
open Base.Or_error.Let_syntax

let convert_int_bound (b : Ast.Syntax.int_bound) : int_bound Or_error.t =
  match b with
  | Ast.Syntax.BConst n -> return (BConst n)
  | Ast.Syntax.BVar _ ->
      Or_error.error_string "symbolic sizes not supported yet"

let rec convert_basic_var_type (tau : Ast.Types.syntax_basic_type) :
    basic_var_type Or_error.t =
  match tau with
  | Ast.Syntax.Boolean -> return TBoolean
  | Ast.Syntax.Integer -> return TInteger
  | Ast.Syntax.IntegerBounded b ->
      let%map b' = convert_int_bound b in
      TIntegerBounded b'
  | Ast.Syntax.Real -> return TReal
  | Ast.Syntax.Pair (tau1, tau2) ->
      let%bind tau1' = convert_basic_var_type tau1 in
      let%map tau2' = convert_basic_var_type tau2 in
      TPair (tau1', tau2')

let convert_var_type (tau : Ast.Types.syntax_type) : var_type Or_error.t =
  match tau with
  | Ast.Syntax.Basic t ->
      let%map t' = convert_basic_var_type t in
      TBasic t'
  | Ast.Syntax.Distribution t ->
      let%map t' = convert_basic_var_type t in
      TDistribution t'

let convert_annotated_var_type
    ((var_name, { var_type; qualifier }) :
      identifier * Ast.Types.annotated_var_type) :
    (identifier * annotated_var_type * typed_expr) Or_error.t =
  let%bind var_type = convert_var_type var_type in
  let wrap_bool expr = { expr; tau = TBoolean } in
  let%map qualifier', constr =
    match qualifier with
    | Ast.Types.VarProgram -> return (VarProgram, wrap_bool (ValB true))
    | Ast.Types.VarUniversal -> return (VarUniversal, wrap_bool (ValB true))
    | Ast.Types.VarProbability ->
        let%map () =
          Result.ok_if_true
            (equal_var_type (TBasic TReal) var_type)
            ~error:
              (Error.createf "Probability variable %s must be real type"
                 var_name)
        in
        let wrap_real expr : typed_expr = { expr; tau = TReal } in
        let var_real : annotated_identifier =
          {
            id = var_name;
            tau = { var_type = TBasic TReal; qualifier = VarUniversal };
            idx = None;
          }
        in
        ( VarUniversal,
          Binop
            ( And,
              Binop (LessOrEqual, wrap_real (Id var_real), wrap_real (ValR 1.0))
              |> wrap_bool,
              Binop (LessOrEqual, wrap_real (ValR 0.0), wrap_real (Id var_real))
              |> wrap_bool )
          |> wrap_bool )
  in
  (var_name, { var_type; qualifier = qualifier' }, constr)

let convert_variables_types (context : Ast.Types.variables_types) :
    (variables_environment * typed_expr list) Or_error.t =
  let true_expr = { expr = ValB true; tau = TBoolean } in
  let%map context', constraints =
    List.map context ~f:convert_annotated_var_type
    |> Or_error.all
    >>| List.map ~f:(fun (x, tau_x, constr) -> ((x, tau_x), constr))
    >>| List.unzip
  in
  ( context',
    List.filter constraints ~f:(fun e -> equal_typed_expr true_expr e |> not) )
