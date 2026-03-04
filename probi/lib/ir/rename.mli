open Types
open Distribution
open Assertions
open Program_states
open Base

val rename_variable :
  identifier -> annotated_identifier -> assertion -> assertion
(** Renaming of variables *)

val instantiate_var_in_p :
  assertion -> annotated_identifier -> value -> assertion Or_error.t
(** Instantiate a variable in assertion p with a value. *)

val replace_var_expr :
  annotated_identifier -> value -> Expr.typed_expr -> Expr.typed_expr Or_error.t

val replace_var_distribution :
  annotated_identifier -> value -> distribution -> distribution Or_error.t

val replace_distr :
  annotated_identifier -> distribution -> assertion -> assertion Or_error.t
(** Replaces a distribution variable with a distribution *)
