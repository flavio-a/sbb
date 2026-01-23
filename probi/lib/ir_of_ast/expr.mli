(* Conversion + typechecking for arithmetic and boolean expressions *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
open Ir.Types
open Ir.Expr
open Base
open Base.Or_error

(* let annotate_identifier (var_types : variables_types)
    (disallowed_qualifiers : var_qualifier list) (x : identifier) :
    (annotated_identifier * basic_var_type) Or_error.t *)

(* let convert_binop (op : ASyntax.aexpr_bin_op) : aexpr_bin_op *)

(* let convert_comp_op (op : ASyntax.aexpr_comp_op) : aexpr_comp_op = *)

(** Given an operation and the types of the two operands, computes the type of
    the result *)
(* let get_operation_result_type (op : aexpr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : basic_var_type Or_error.t *)

val convert_aexpr :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_types ->
  Ast.Syntax.aexpr ->
  typed_aexpr Or_error.t
(** Check that an arithmetic expression is correctly defined given some variable
    typings, and convert it to IR. *)

(* let check_same_type ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) (allowed_types : basic_var_type list)
    (op_str : string) (a1 : ASyntax.aexpr) (a2 : ASyntax.aexpr) :
    (typed_aexpr * typed_aexpr) Or_error.t = *)

val convert_bexpr :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_types ->
  ASyntax.bexpr ->
  bexpr t
(** Check that a boolean expression is correctly defined given some variable
    typings, and convert it to IR. *)

val convert_indexed_bexpr :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_types ->
  ASyntax.indexed_bexpr ->
  indexed_bexpr Base.Or_error.t
(** Check that an indexed boolean expression is correctly defined given some
    variable typings, and convert it to IR.. *)

val convert_distribution :
  ?_disallowed_qualifiers:var_qualifier list ->
  variables_types ->
  ASyntax.distribution ->
  distribution Or_error.t
(** Check that one distribution is correctly defined given some variable
    typings, and convert it to IR. *)
