open Types
open Program_states
open Expr
open Distribution
open Assertions
open Base

val typed_expr_of_value : value -> typed_expr
(** Transforms a value in a typed expression *)

val rename_var_expr :
  identifier -> annotated_identifier -> typed_expr -> typed_expr
(** Renaming of variables in expressions *)

val rename_variable :
  identifier -> annotated_identifier -> assertion -> assertion
(** Renaming of variables in assertions *)

val replace_var_distribution :
  annotated_identifier -> value -> distribution -> distribution Or_error.t
(** Replacement of variable with a value in distributions *)

val replace_var_expr :
  annotated_identifier -> value -> Expr.typed_expr -> Expr.typed_expr Or_error.t
(** Replacement of variable with a value in expressions *)

val replace_var :
  annotated_identifier -> value -> assertion -> assertion Or_error.t
(** Replacement of variable with a value in assertions *)

val replace_distr_expr :
  annotated_identifier -> distribution -> typed_expr -> typed_expr Or_error.t
(** Replaces a distribution variable with a distribution in expressions *)

val replace_distr :
  annotated_identifier -> distribution -> assertion -> assertion Or_error.t
(** Replaces a distribution variable with a distribution in assertions *)
