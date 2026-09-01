(** Matching of a uniform distribution through a function, via rule C-TRANS. *)

(* open Ir.Types *)
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t
open Unifiers
open Match_distributions

val match_unif_transform :
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  typed_expr ->
  bool

val find_matching_distr :
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  (distr_match * assertion list * unifier list) option
