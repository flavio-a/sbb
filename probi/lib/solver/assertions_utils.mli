(** Mostly deconstructors *)

open Solver_assertions_t
module Syntax = Assertions.Syntax
open Base

val is_star : assertion -> assertion list option
val is_and : assertion -> assertion list option
val is_dist : assertion -> (Syntax.indexed_aexpr * Syntax.distribution) option
val is_sure : assertion -> (Syntax.bexpr * int) option
val is_conditioning : assertion -> decorated_conditioning option
val solver_of_syntax : Assertions.Syntax.assertion -> assertion
val assertion_of_assertion_tree : assertion_tree -> assertion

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

val rename_variable : identifier -> identifier -> assertion -> assertion
(** Renaming of variables

    Caveats: (1) assertion names are never renamed (even if they match), only
    "regular" variables are (2) renaming doesn't go through named assertions,
    all names in separately defined assertions are free. For instance, renaming
    x to y in `(x ~ mu) * p` where `p := |(x = 0)<1>|` doesn't rename the x in
    p. *)

val instantiate_var_in_p :
  Assertions.Types.variables_types ->
  Assertions.Types.basic_var_type ->
  assertion ->
  identifier ->
  Assertions.Program_states.value ->
  assertion Or_error.t
(** Instantiate a variable in assertion p with a value.

    Does not go through named assertions (see docs of rename_variable) *)
