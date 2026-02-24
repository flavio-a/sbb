open Types
open Distribution
open Assertions
open Program_states
open Base

val rename_variable :
  identifier -> annotated_identifier -> assertion -> assertion
(** Renaming of variables

    Caveats: (1) assertion names are never renamed (even if they match), only
    "regular" variables are (2) renaming doesn't go through named assertions,
    all names in separately defined assertions are free. For instance, renaming
    x to y in `(x ~ mu) * p` where `p := |(x = 0)<1>|` doesn't rename the x in
    p. *)

val instantiate_var_in_p :
  assertion -> annotated_identifier -> value -> assertion Or_error.t
(** Instantiate a variable in assertion p with a value.

    Does not go through named assertions (see docs of rename_variable) *)

val replace_var_expr :
  annotated_identifier -> value -> Expr.typed_expr -> Expr.typed_expr Or_error.t

val replace_var_distribution :
  annotated_identifier -> value -> distribution -> distribution Or_error.t
