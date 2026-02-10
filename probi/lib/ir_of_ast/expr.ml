(* Conversion + typechecking for arithmetic and boolean expressions *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
open Ir.Expr
open Base
open Base.Or_error

let annotate_identifier (var_types : variables_types)
    (disallowed_qualifiers : var_qualifier list) (x : identifier) :
    (annotated_identifier * basic_var_type) Or_error.t =
  match List.Assoc.find ~equal:equal_identifier var_types x with
  | Some tau -> (
      match tau with
      | { var_type = TBasic tau_b; qualifier } ->
          if List.mem ~equal:equal_var_qualifier disallowed_qualifiers qualifier
          then
            errorf "Variable %s has qualifier %s, not allowed in this context" x
              (show_var_qualifier qualifier)
          else Ok ({ id = x; tau }, tau_b)
      | { var_type = TDistribution _; _ } ->
          errorf
            "Variable %s has type %s (not a basic type) in arithmetic \
             expression"
            x
            (show_annotated_var_type tau))
  | None -> errorf "Variable %s is not defined in arithmetic expression" x

let convert_binop (op : ASyntax.aexpr_bin_op) : aexpr_bin_op =
  match op with
  | ASyntax.Plus -> Plus
  | ASyntax.Minus -> Minus
  | ASyntax.Times -> Times
  | ASyntax.Xor -> Xor
  | ASyntax.Mod -> Mod

(* let convert_comp_op (op : ASyntax.aexpr_comp_op) : aexpr_comp_op =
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
  else Ok ()

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let get_operation_result_type (op : aexpr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : basic_var_type Or_error.t =
  let check_binop (allowed_types : basic_var_type list) (op : string)
      (t1 : basic_var_type) (t2 : basic_var_type) =
    are_same_type t1 t2 >>= fun () ->
    if List.mem ~equal:equal_basic_var_type allowed_types t1 then Ok t1
    else
      errorf "Trying to %s sub-expressions of type %s" op
        (show_basic_var_type t1)
  in
  match op with
  | Plus -> check_binop [ TInteger; TReal; TBoolean ] "sum" t1 t2
  | Minus -> check_binop [ TInteger; TReal ] "subtract" t1 t2
  | Times -> check_binop [ TInteger; TReal; TBoolean ] "multiply" t1 t2
  | Xor -> check_binop [ TBoolean ] "xor" t1 t2
  | Mod -> check_binop [ TInteger ] "modulus" t1 t2
  | Equal ->
      check_binop [ TInteger; TReal; TBoolean ] "equality" t1 t2
      >>| Fn.const TBoolean

(** Check that an arithmetic expression is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_aexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) : Ast.Syntax.aexpr -> typed_aexpr Or_error.t =
  let rec go (a : Ast.Syntax.aexpr) =
    match a with
    | Id x ->
        annotate_identifier var_types disallowed_qualifiers x
        >>| fun (x', tau_b) -> { expr = Id x'; tau = tau_b }
    | ValI n -> return { expr = ValI n; tau = TInteger }
    | ValB b -> return { expr = ValB b; tau = TBoolean }
    | ValR v -> return { expr = ValR v; tau = TReal }
    | Binop (op, a1, a2) ->
        go a1 >>= fun a1 ->
        go a2 >>= fun a2 ->
        let op = convert_binop op in
        get_operation_result_type op a1.tau a2.tau >>| fun tout ->
        { expr = Binop (op, a1, a2); tau = tout }
    | TernaryOp (ag, a1, a2) ->
        go ag >>= fun ag ->
        go a1 >>= fun a1 ->
        go a2 >>= fun a2 ->
        if not (equal_basic_var_type TBoolean ag.tau) then
          errorf "ternary opeartor has guard of type %s"
            (show_basic_var_type ag.tau)
        else
          are_same_type a1.tau a2.tau >>| fun () ->
          { expr = TernaryOp (ag, a1, a2); tau = a1.tau }
  in
  go

let check_same_type ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) (allowed_types : basic_var_type list)
    (op_str : string) (a1 : ASyntax.aexpr) (a2 : ASyntax.aexpr) :
    (typed_aexpr * typed_aexpr) Or_error.t =
  convert_aexpr ~disallowed_qualifiers var_types a1 >>= fun a1 ->
  convert_aexpr ~disallowed_qualifiers var_types a2 >>= fun a2 ->
  if not (equal_basic_var_type a1.tau a2.tau) then
    errorf "Sub-expressions (%s) and (%s) have different types"
      (show_typed_aexpr a1) (show_typed_aexpr a2)
  else if List.mem ~equal:equal_basic_var_type allowed_types a1.tau then
    return (a1, a2)
  else
    errorf "Trying to %s sub-expressions of type %s" op_str
      (show_basic_var_type a1.tau)

(** Check that a boolean expression is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_bexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) : ASyntax.bexpr -> bexpr t =
  let check_equal =
    check_same_type ~disallowed_qualifiers var_types
      [ TInteger; TReal; TBoolean ]
  in
  let check_comparison =
    check_same_type ~disallowed_qualifiers var_types [ TInteger; TReal ]
      "compare"
  in
  let repack constructor (a1, a2) : bexpr = Comparison (constructor, a1, a2) in
  let rec go (b : ASyntax.bexpr) =
    match b with
    | BTrue -> return BTrue
    | Comparison (op, a1, a2) -> (
        match op with
        | Equal -> check_equal "equate" a1 a2 >>| repack Equal
        | NotEqual -> check_equal "disequate" a1 a2 >>| repack NotEqual
        | LessOrEqual -> check_comparison a1 a2 >>| repack LessOrEqual
        | LessThan -> check_comparison a1 a2 >>| repack LessThan
        | GreaterOrEqual -> check_comparison a1 a2 >>| repack GreaterOrEqual
        | GreaterThan -> check_comparison a1 a2 >>| repack GreaterThan)
    | BAnd (b1, b2) ->
        go b1 >>= fun b1 ->
        go b2 >>= fun b2 -> return (BAnd (b1, b2) : bexpr)
    | BOr (b1, b2) ->
        go b1 >>= fun b1 ->
        go b2 >>= fun b2 -> return (BOr (b1, b2) : bexpr)
  in
  go

(** Check that an indexed boolean expression is correctly defined given some
    variable typings, and convert it to IR.. *)
let convert_indexed_bexpr ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) :
    ASyntax.indexed_bexpr -> indexed_bexpr Base.Or_error.t =
  let check_equal op a1 a2 =
    check_same_type ~disallowed_qualifiers var_types
      [ TInteger; TReal; TBoolean ]
      op a1 a2
  in
  let check_comparison a1 a2 =
    check_same_type ~disallowed_qualifiers var_types [ TInteger; TReal ]
      "compare" a1 a2
  in
  let rec go (b : ASyntax.indexed_bexpr) =
    match b with
    | Comparison (op, (a1, i1), (a2, i2)) -> (
        let repack constructor (a1, a2) : indexed_bexpr =
          Comparison (constructor, (a1, i1), (a2, i2))
        in
        match op with
        | Equal -> check_equal "equate" a1 a2 >>| repack Equal
        | NotEqual -> check_equal "disequate" a1 a2 >>| repack NotEqual
        | LessOrEqual -> check_comparison a1 a2 >>| repack LessOrEqual
        | LessThan -> check_comparison a1 a2 >>| repack LessThan
        | GreaterOrEqual -> check_comparison a1 a2 >>| repack GreaterOrEqual
        | GreaterThan -> check_comparison a1 a2 >>| repack GreaterThan)
    | BAnd (b1, b2) ->
        go b1 >>= fun b1 ->
        go b2 >>= fun b2 -> return (BAnd (b1, b2))
    | BOr (b1, b2) ->
        go b1 >>= fun b1 ->
        go b2 >>= fun b2 -> return (BOr (b1, b2))
  in
  go

(** Check that one distribution is correctly defined given some variable
    typings, and convert it to IR. *)
let convert_distribution ?(_disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) (mu : ASyntax.distribution) :
    distribution Or_error.t =
  match mu with
  | BernoulliF p ->
      if Float.between ~low:0.0 ~high:1.0 p then return (BernoulliF p)
      else
        errorf "The probability of %s should be between 0 and 1"
          (ASyntax.show_distribution mu)
  | BernoulliI i ->
      annotate_identifier var_types [ VarProgram ] i >>= fun (i, _) ->
      if equal_var_type (TBasic TReal) i.tau.var_type then return (BernoulliI i)
      else
        errorf "Variable %s in %s should be a real variable" i.id
          (ASyntax.show_distribution mu)
  | Uniform n -> return (Uniform n)
  | Id i -> (
      match List.Assoc.find ~equal:equal_identifier var_types i with
      | Some tau -> (
          match tau with
          | { var_type = TDistribution _; _ } -> return (Id { id = i; tau })
          | _ -> errorf "Variable %s does not define a distribution" i)
      | None -> errorf "Variable %s is not defined" i)
