(* Conversion + typechecking for arithmetic and boolean expressions *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
open Ir.Types
open Ir.Expr
open Ir.Environment
open Ir.Distribution
open Base
open Base.Or_error
open Base.Or_error.Let_syntax

(* Annotate an identifier given a context.

  Non-program variables always have index None
  *)
let annotate_identifier (var_types : variables_environment)
    (disallowed_qualifiers : var_qualifier list) (idx : int option)
    (x : identifier) : (annotated_identifier * basic_var_type) Or_error.t =
  match List.Assoc.find ~equal:equal_identifier var_types x with
  | Some tau -> (
      let tau' = env_to_var_type tau in
      match tau' with
      | { var_type = TBasic tau_b; qualifier } ->
          if List.mem ~equal:equal_var_qualifier disallowed_qualifiers qualifier
          then
            errorf "Variable %s has qualifier %s, not allowed in this context" x
              (show_var_qualifier qualifier)
          else
            let idx = if is_program_variable_type tau then idx else None in
            return ({ id = x; tau = tau'; idx }, tau_b)
      | { var_type = TDistribution _; _ } ->
          errorf
            "Variable %s has type %s (not a basic type) in arithmetic \
             expression"
            x
            (show_annotated_var_type tau'))
  | None -> errorf "Variable %s is not defined in arithmetic expression" x

let convert_unop (op : ASyntax.aexpr_un_op) : expr_un_op =
  match op with ASyntax.First -> First | ASyntax.Second -> Second

let convert_binop (op : ASyntax.aexpr_bin_op) : expr_bin_op =
  match op with
  | ASyntax.Plus -> Plus
  | ASyntax.Minus -> Minus
  | ASyntax.Times -> Times
  | ASyntax.And -> And
  | ASyntax.Or -> Or
  | ASyntax.Xor -> Xor
  | ASyntax.Mod -> Mod
  | ASyntax.Comma -> Comma

(* let convert_comp_op (op : ASyntax.aexpr_comp_op) : expr_bin_op =
  match op with
  | ASyntax.Equal -> Equal
  | ASyntax.NotEqual -> NotEqual
  | ASyntax.LessOrEqual -> LessOrEqual
  | ASyntax.LessThan -> LessThan
  | ASyntax.GreaterOrEqual -> GreaterOrEqual
  | ASyntax.GreaterThan -> GreaterThan *)

let are_same_type (t1 : basic_var_type) (t2 : basic_var_type) : unit Or_error.t
    =
  if not (equal_basic_var_type t1 t2) then
    errorf "Sub-expressions have different types (%s and %s)"
      (show_basic_var_type t1) (show_basic_var_type t2)
  else return ()

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let get_unop_result_type (op : expr_un_op) (t : basic_var_type) :
    basic_var_type Or_error.t =
  match (op, t) with
  | Not, TBoolean -> return TBoolean
  | First, TPair (tau, _) -> return tau
  | Second, TPair (_, tau) -> return tau
  | _ ->
      errorf "Can apply %s to type %s" (show_expr_un_op op)
        (show_basic_var_type t)

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let get_binop_result_type (op : expr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : basic_var_type Or_error.t =
  let check_binop (allowed_types : basic_var_type list) (op : string)
      (t1 : basic_var_type) (t2 : basic_var_type) =
    let%bind _ = are_same_type t1 t2 in
    if List.mem ~equal:equal_basic_var_type allowed_types t1 then return t1
    else
      errorf "Trying to %s sub-expressions of type %s" op
        (show_basic_var_type t1)
  in
  match op with
  | Plus -> check_binop [ TInteger; TReal ] "sum" t1 t2
  | Minus -> check_binop [ TInteger; TReal ] "subtract" t1 t2
  | Times -> check_binop [ TInteger; TReal ] "multiply" t1 t2
  | Mod -> check_binop [ TInteger ] "modulus" t1 t2
  | Xor -> check_binop [ TBoolean ] "xor" t1 t2
  | Or -> check_binop [ TBoolean ] "or" t1 t2
  | And -> check_binop [ TBoolean ] "and" t1 t2
  | Equal ->
      check_binop [ TInteger; TReal; TBoolean ] "equality" t1 t2
      >>| Fn.const TBoolean
  | NotEqual ->
      check_binop [ TInteger; TReal; TBoolean ] "inequality" t1 t2
      >>| Fn.const TBoolean
  | LessOrEqual | LessThan | GreaterOrEqual | GreaterThan ->
      check_binop [ TInteger; TReal ] "comparison" t1 t2 >>| Fn.const TBoolean
  | Comma -> return (TPair (t1, t2))

(** Check that an arithmetic expression is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_aexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_environment) (idx : int option) :
    Ast.Syntax.aexpr -> typed_expr Or_error.t =
  let rec go (a : Ast.Syntax.aexpr) =
    match a with
    | Id x ->
        let%map x', tau_b =
          annotate_identifier var_types disallowed_qualifiers idx x
        in
        { expr = Id x'; tau = tau_b }
    | ValI n -> return { expr = ValI n; tau = TInteger }
    | ValB b -> return { expr = ValB b; tau = TBoolean }
    | ValR v -> return { expr = ValR v; tau = TReal }
    | Unop (op, a) ->
        let%bind a = go a in
        let op = convert_unop op in
        let%map tout = get_unop_result_type op a.tau in
        { expr = Unop (op, a); tau = tout }
    | Binop (op, a1, a2) ->
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        let op = convert_binop op in
        let%map tout = get_binop_result_type op a1.tau a2.tau in
        { expr = Binop (op, a1, a2); tau = tout }
    | TernaryOp (ag, a1, a2) ->
        let%bind ag = go ag in
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        if not (equal_basic_var_type TBoolean ag.tau) then
          errorf "ternary opeartor has guard of type %s"
            (show_basic_var_type ag.tau)
        else
          let%map _ = are_same_type a1.tau a2.tau in
          { expr = TernaryOp (ag, a1, a2); tau = a1.tau }
  in
  go

let check_same_type ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_environment)
    (allowed_types : basic_var_type list option) (op_str : string)
    (a1 : ASyntax.aexpr) (idx1 : int option) (a2 : ASyntax.aexpr)
    (idx2 : int option) : (typed_expr * typed_expr) Or_error.t =
  convert_aexpr ~disallowed_qualifiers var_types idx1 a1 >>= fun a1 ->
  convert_aexpr ~disallowed_qualifiers var_types idx2 a2 >>= fun a2 ->
  if not (equal_basic_var_type a1.tau a2.tau) then
    errorf "Sub-expressions (%s) and (%s) have different types"
      (show_typed_expr a1) (show_typed_expr a2)
  else
    let is_type_allowed : bool =
      match allowed_types with
      | None -> true
      | Some allowed_types ->
          List.mem ~equal:equal_basic_var_type allowed_types a1.tau
    in
    if is_type_allowed then return (a1, a2)
    else
      errorf "Trying to %s sub-expressions of type %s" op_str
        (show_basic_var_type a1.tau)

(** Check that one distribution is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_distribution ?(_disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_environment) (mu : ASyntax.distribution) :
    distribution Or_error.t =
  match mu with
  | BernoulliF p ->
      if Float.between ~low:0.0 ~high:1.0 p then return (BernoulliF p)
      else
        errorf "The probability of %s should be between 0 and 1"
          (ASyntax.show_distribution mu)
  | BernoulliI i ->
      let%bind i, _ = annotate_identifier var_types [ VarProgram ] None i in
      if equal_var_type (TBasic TReal) i.tau.var_type then return (BernoulliI i)
      else
        errorf "Variable %s in %s should be a real variable" i.id
          (ASyntax.show_distribution mu)
  | Uniform n -> return (Uniform n)
  | Id i -> (
      match List.Assoc.find ~equal:equal_identifier var_types i with
      | Some tau -> (
          let tau' = env_to_var_type tau in
          match tau' with
          | { var_type = TDistribution _; qualifier = VarUniversal }
          | { var_type = TDistribution _; qualifier = VarExistential } ->
              return (Id { id = i; tau = tau'; idx = None })
          | { var_type = TDistribution _; qualifier } ->
              errorf "A variable distribution can't have qualifier %s"
                (show_var_qualifier qualifier)
          | { var_type = TBasic _; _ } ->
              errorf "Variable %s does not define a distribution" i)
      | None -> errorf "Variable %s is not defined" i)

(** Check that a boolean expression is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_bexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_environment) (idx : int option) :
    ASyntax.bexpr -> typed_expr t =
  let check_equal op_str a1 a2 =
    check_same_type ~disallowed_qualifiers var_types None op_str a1 idx a2 idx
  in
  let check_comparison a1 a2 =
    check_same_type ~disallowed_qualifiers var_types
      (Some [ TInteger; TReal ])
      "compare" a1 idx a2 idx
  in
  let repack constructor (a1, a2) : typed_expr =
    { expr = Binop (constructor, a1, a2); tau = TBoolean }
  in
  let rec go (b : ASyntax.bexpr) =
    let check_bools op_str b1 b2 =
      let%bind b1 = go b1 in
      if not (equal_basic_var_type b1.tau TBoolean) then
        errorf "Sub-expressions (%s) of %s should be type bool"
          (show_typed_expr b1) op_str
      else
        let%bind b2 = go b2 in
        if not (equal_basic_var_type b2.tau TBoolean) then
          errorf "Sub-expressions (%s) of %s should be type bool"
            (show_typed_expr b2) op_str
        else return (b1, b2)
    in
    match b with
    | BTrue -> return { expr = ValB true; tau = TBoolean }
    | Comparison (op, a1, a2) -> (
        match op with
        | Equal -> check_equal "equate" a1 a2 >>| repack Equal
        | NotEqual -> check_equal "disequate" a1 a2 >>| repack NotEqual
        | LessOrEqual -> check_comparison a1 a2 >>| repack LessOrEqual
        | LessThan -> check_comparison a1 a2 >>| repack LessThan
        | GreaterOrEqual -> check_comparison a1 a2 >>| repack GreaterOrEqual
        | GreaterThan -> check_comparison a1 a2 >>| repack GreaterThan)
    | BAnd (b1, b2) -> check_bools "and" b1 b2 >>| repack And
    | BOr (b1, b2) -> check_bools "or" b1 b2 >>| repack Or
    | BMarginalsEq (mu, idx_list, mu') ->
        let%bind mu = convert_distribution var_types mu in
        let%bind mu' = convert_distribution var_types mu' in
        let mu_types = output_type_of_distribution mu |> flatten_pair_types in
        let mu'_types = output_type_of_distribution mu' |> flatten_pair_types in
        let check_one_type tau idx =
          List.nth mu_types idx
          |> Or_error.of_option
               ~error:
                 (Error.createf
                    "Distribution %s doesn't have output type with index %d"
                    (show_distribution mu) idx)
          >>= fun tau_mu ->
          Result.ok_if_true
            (equal_basic_var_type tau tau_mu)
            ~error:
              (Error.createf
                 "Output types don't match in marginals equality: %s[%d] != %s"
                 (show_distribution mu) idx (show_distribution mu'))
        in
        (match List.map2 mu'_types idx_list ~f:check_one_type with
          | List.Or_unequal_lengths.Ok taus ->
              taus |> Or_error.combine_errors_unit
          | List.Or_unequal_lengths.Unequal_lengths ->
              errorf
                "List of indices must be the same length as the number of \
                 output types of rhs: %s"
                (Ast.Syntax.show_bexpr b))
        >>| fun () -> { expr = MarginalsEq (mu, idx_list, mu'); tau = TBoolean }
  in
  go

(* marginals(mu0-mu1)[0] = (mu0) *)

(** Check that an indexed boolean expression is correctly defined given some
    variable typings, and convert it to IR.. *)
let convert_indexed_bexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_environment) :
    ASyntax.indexed_bexpr -> typed_expr Base.Or_error.t =
  let check_equal op (a1, i1) (a2, i2) =
    check_same_type ~disallowed_qualifiers var_types
      (Some [ TInteger; TReal; TBoolean ])
      op a1 (Some i1) a2 (Some i2)
  in
  let check_comparison (a1, i1) (a2, i2) =
    check_same_type ~disallowed_qualifiers var_types
      (Some [ TInteger; TReal ])
      "compare" a1 (Some i1) a2 (Some i2)
  in
  let repack constructor (a1, a2) : typed_expr =
    { expr = Binop (constructor, a1, a2); tau = TBoolean }
  in
  let rec go (b : ASyntax.indexed_bexpr) =
    let check_bools op_str b1 b2 =
      go b1 >>= fun b1 ->
      if not (equal_basic_var_type b1.tau TBoolean) then
        errorf "Sub-expressions (%s) of %s should be type bool"
          (show_typed_expr b1) op_str
      else
        go b2 >>= fun b2 ->
        if not (equal_basic_var_type b2.tau TBoolean) then
          errorf "Sub-expressions (%s) of %s should be type bool"
            (show_typed_expr b2) op_str
        else return (b1, b2)
    in
    match b with
    | Comparison (op, ai1, ai2) -> (
        match op with
        | Equal -> check_equal "equate" ai1 ai2 >>| repack Equal
        | NotEqual -> check_equal "disequate" ai1 ai2 >>| repack NotEqual
        | LessOrEqual -> check_comparison ai1 ai2 >>| repack LessOrEqual
        | LessThan -> check_comparison ai1 ai2 >>| repack LessThan
        | GreaterOrEqual -> check_comparison ai1 ai2 >>| repack GreaterOrEqual
        | GreaterThan -> check_comparison ai1 ai2 >>| repack GreaterThan)
    | BAnd (b1, b2) -> check_bools "and" b1 b2 >>| repack And
    | BOr (b1, b2) -> check_bools "or" b1 b2 >>| repack Or
  in
  go
