(** Matching of a uniform distribution through a function, via rule C-TRANS. *)

(* open Ir.Types *)
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t

val match_uniform_transform :
  allow_own_var_change:bool ->
  Z3.context ->
  quantified_identifier list ->
  typed_expr list ->
  assertion ->
  typed_expr ->
  distribution ->
  typed_expr ->
  bool
(** Matches expressions through UNIF-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)]

    The variables of [f] other than [e1] must be deterministic: quantified, or,
    when [allow_own_var_change] is set, owned in P (rule OWN-VAR-CHANGE, which
    rewrites P with a change of variable). The latter is only sound when the
    match is precise and consumed whole -- not when it is carried into C-CONS.
*)
