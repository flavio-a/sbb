(** Encoding of (program) state in the SMT-solver. *)

open Ir.Types
open Ir.Program_states
open Base

type accessors_association = (identifier, Z3.Expr.expr) Hashtbl.t
(** Variables accessors: it's an association from identifiers to Z3 expressions
    that retrieves that value. *)

type pair_names = { sort : string; fst : string; snd : string; mkpair : string }

val mk_basic_sort : Z3.context -> basic_var_type -> Z3.Sort.sort
val get_variable_sort : Z3.context -> var_type -> Z3.Sort.sort option

val encode_pair_value :
  Z3.context ->
  Z3.Expr.expr * Z3.Sort.sort ->
  Z3.Expr.expr * Z3.Sort.sort ->
  Z3.Expr.expr * Z3.Sort.sort

val encode_program_value : Z3.context -> value -> Z3.Expr.expr * Z3.Sort.sort
(** Encodes a value as a Z3 expression *)

val make_vars_accessors :
  prefix:string ->
  Z3.context ->
  variables_environment ->
  accessors_association * Z3.Expr.expr list
(** Returns a list of accessors (Z3 expr) to varaibles. Return an association
    identifier -> Z3 expression and a list of the expressions that make up the
    program state. [prefix] is added to program variables. *)

val update_st_vars_accessors :
  variables_environment ->
  accessors_association ->
  accessors_association ->
  accessors_association
(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
