(** Matching of a uniform distribution through a function, via rule C-TRANS. *)

(* open Ir.Types *)
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t

val match_uniform_transform :
  match_precise:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  typed_expr ->
  bool
(** Matches expressions through C-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)] *)
