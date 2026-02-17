(** Encoding of (program) state in the SMT-solver. *)

open Encode_expr
open Ir.Types
open Ir.Expr
open Base

val get_variable_sort : Z3.context -> var_type -> Z3.Sort.sort option

val make_split_accessors :
  ?prefix:string ->
  Z3.context ->
  Z3.Sort.sort ->
  Z3.Expr.expr list * accessors_association
(** Returns a list of variables that together make the state, and an association
    to access them. *)

val make_vars_accessors :
  prefix:string ->
  Z3.context ->
  variables_types ->
  accessors_association * Z3.Expr.expr list
(** Returns a list of accessors (Z3 expr) to varaibles. Return an association
    identifier -> Z3 expression and a list of the expressions that make up the
    program state. [prefix] is added to program variables. *)

val update_st_vars_accessors :
  variables_types ->
  accessors_association ->
  accessors_association ->
  accessors_association
(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
