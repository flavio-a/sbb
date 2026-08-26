(* Conversion + typechecking for expressions *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
open Ir.Types
open Ir.Expr
open Base

val convert_expr :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_environment ->
  int option ->
  Ast.Syntax.syntax_expr ->
  typed_expr Or_error.t
(** Check that an expression is correctly defined given some variable typings,
    and convert it to IR. Arithmetic and boolean sub-expressions nest
    arbitrarily. *)

val convert_indexed_bexpr :
  ?disallowed_qualifiers:var_qualifier list ->
  variables_environment ->
  ASyntax.indexed_bexpr ->
  typed_expr Base.Or_error.t
(** Check that an indexed boolean expression is correctly defined given some
    variable typings, and convert it to IR.. *)

val convert_distribution :
  ?_disallowed_qualifiers:var_qualifier list ->
  variables_environment ->
  ASyntax.distribution ->
  Ir.Distribution.distribution Or_error.t
(** Check that one distribution is correctly defined given some variable
    typings, and convert it to IR. *)
