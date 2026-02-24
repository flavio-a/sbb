(** Mostly deconstructors *)

open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Base

val is_star : assertion -> assertion list option
val is_and : assertion -> assertion list option
val is_dist : assertion -> (typed_expr * distribution) option
val is_sure : assertion -> typed_expr option
val is_conditioning : assertion -> decorated_conditioning option

val remove_from_top_level : assertion_tree -> assertion -> assertion
(** Given a sub assertion f and an assertion p, it removes f from the top level
    *-conjuction (either * or ∧) if it can find it. If p is not a *-conjunction,
    or if f is not one of the conjuncts, raises Invalid_argument. *)

val find_matching_star_conjunct :
  (assertion -> bool) -> assertion -> assertion -> assertion list option
(** Given a predicate on assertions and two assertions p, q, checks if they are
    both star at the top level and find a *-conjunct that appears in both and
    satisfy the predicate. *)

val fresh_name : Properties.FV.var_set -> identifier
(** Get a name fresh wrt to the given set of identifiers. *)
