open Types
open Freevars
open Expr
open Distribution
open Assertions
open Base

(** A replacement tells how to substitute a variable. A variable can be
    substituted either with an expression or with a distribution. *)
type replacement =
  | RExpr of typed_expr
  | RDistr of distribution [@deriving show, eq]

type def_equality = (annotated_identifier * replacement[@deriving show, eq])
(** A definition equality is an equality of the form [x = R] for [x] a variable
    and [R] a replacement. *)

val fv_repl : replacement -> var_set

val fv_annotated_repl : replacement -> annotated_identifier list
(** The set of variables in an replacement, annotated *)

val apply_repl :
  (annotated_identifier -> typed_expr -> 'a -> 'a Or_error.t) ->
  (annotated_identifier -> distribution -> 'a -> 'a Or_error.t) ->
  annotated_identifier ->
  replacement ->
  'a ->
  'a option

val apply_repl_expr :
  annotated_identifier -> replacement -> typed_expr -> typed_expr option

val apply_repl_assertion :
  annotated_identifier -> replacement -> assertion -> assertion option

val apply_repl_distribution :
  annotated_identifier -> replacement -> distribution -> distribution option

val apply_repl_def_equality :
  annotated_identifier -> replacement -> def_equality -> def_equality option

val is_def_eq : typed_expr -> def_equality option
val expr_of_def_equality : def_equality -> typed_expr
