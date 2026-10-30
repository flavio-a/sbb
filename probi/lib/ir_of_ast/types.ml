(** Utilities to convert AST types to IR types *)

open Ir.Types
open Ir.Expr
open Base
open Base.Or_error.Let_syntax

(** [convert_int_bound env b] converts a bound. A symbolic bound [BVar n] must
    name a size variable of [env] (qualifier [VarSize], type [Int]). [env] is
    the variables declared *before* the type being converted, so a size cannot
    be used before its declaration. *)
let convert_int_bound (env : variables_environment) (b : Ast.Syntax.int_bound) :
    int_bound Or_error.t =
  match b with
  | Ast.Syntax.BConst n -> return (BConst n)
  | Ast.Syntax.BVar n -> (
      match List.Assoc.find ~equal:equal_identifier env n with
      | None ->
          Or_error.errorf
            "Size %s is not declared (a size must be declared with @size \
             before the types that use it)"
            n
      | Some { qualifier = VarSize; var_type = TBasic TInteger } ->
          return (BVar n)
      | Some _ ->
          Or_error.errorf "Variable %s is used as a size but not declared @size"
            n)

let rec convert_basic_var_type (env : variables_environment)
    (tau : Ast.Types.syntax_basic_type) : basic_var_type Or_error.t =
  match tau with
  | Ast.Syntax.Boolean -> return TBoolean
  | Ast.Syntax.Integer -> return TInteger
  | Ast.Syntax.IntegerBounded b ->
      let%map b' = convert_int_bound env b in
      TIntegerBounded b'
  | Ast.Syntax.Real -> return TReal
  | Ast.Syntax.Pair (tau1, tau2) ->
      let%bind tau1' = convert_basic_var_type env tau1 in
      let%map tau2' = convert_basic_var_type env tau2 in
      TPair (tau1', tau2')

let convert_var_type (env : variables_environment) (tau : Ast.Types.syntax_type)
    : var_type Or_error.t =
  match tau with
  | Ast.Syntax.Basic t ->
      let%map t' = convert_basic_var_type env t in
      TBasic t'
  | Ast.Syntax.Distribution t ->
      let%map t' = convert_basic_var_type env t in
      TDistribution t'

(** Converts one declaration, in the environment [env] of the declarations
    before it. Returns the identifier, its IR type and the pure constraint the
    declaration implies ([true] if none). *)
let convert_annotated_var_type (env : variables_environment)
    ((var_name, { var_type; qualifier }) :
      identifier * Ast.Types.annotated_var_type) :
    (identifier * annotated_var_type * typed_expr) Or_error.t =
  let%bind var_type = convert_var_type env var_type in
  let wrap_bool expr = { expr; tau = TBoolean } in
  let%map qualifier', constr =
    match qualifier with
    | Ast.Types.VarProgram -> return (VarProgram, wrap_bool (ValB true))
    | Ast.Types.VarUniversal -> return (VarUniversal, wrap_bool (ValB true))
    | Ast.Types.VarSize ->
        let%map () =
          Result.ok_if_true
            (equal_var_type (TBasic TInteger) var_type)
            ~error:
              (Error.createf "Size variable %s must be of type Int" var_name)
        in
        let var_int : annotated_identifier =
          {
            id = var_name;
            tau = { var_type = TBasic TInteger; qualifier = VarSize };
            idx = None;
          }
        in
        ( VarSize,
          Binop
            ( GreaterOrEqual,
              { expr = Id var_int; tau = TInteger },
              { expr = ValI 1; tau = TInteger } )
          |> wrap_bool )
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
  (* Each declaration is converted in the environment of the previous ones *)
  let%map context', constraints =
    List.fold_result context ~init:([], []) ~f:(fun (env, constrs) decl ->
        let%map x, tau_x, constr = convert_annotated_var_type env decl in
        (env @ [ (x, tau_x) ], constrs @ [ constr ]))
  in
  ( context',
    List.filter constraints ~f:(fun e -> equal_typed_expr true_expr e |> not) )
