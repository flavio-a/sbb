(** Internal representation (IR) for assertions *)

open Types
open Program_states
open Expr
open Distribution
open Freevars
open Base

type assertion = {
  p : assertion_tree;
  and_star_simplified : bool;
  precise : bool;
}
(** Decorated assertions *)

and decorated_conditioning = {
  eta : distribution;
  v : string;
  exprs : typed_expr list;
      (** Expressions |E = v| that partitions a conditioning. We only store the
          E (v must be the conditioning variable) *)
  p : assertion;
}

and assertion_tree =
  | Pure of typed_expr
  | Sure of typed_expr
  | Dist of typed_expr * distribution
  | Relational of typed_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Conditioning of decorated_conditioning
[@@deriving eq, show]

val assertion_of_assertion_tree :
  ?and_star_simplified:bool -> assertion_tree -> assertion

val aoat : ?and_star_simplified:bool -> assertion_tree -> assertion

val pure_true : assertion
(** [[true]] assertion *)

(* Deconstructors *)
val is_star : assertion -> assertion list option
val is_and : assertion -> assertion list option
val is_dist : assertion -> (typed_expr * distribution) option
val is_sure : assertion -> typed_expr option
val is_sure_pure : assertion -> typed_expr option
val is_conditioning : assertion -> decorated_conditioning option
val is_existential : assertion -> (string * var_type * assertion) option

val match_pure_sure : typed_expr -> assertion -> bool
(** [p == |e|] or [p == [e]] *)

val match_true : assertion -> bool
(** [p == |true|] or [p == [true]] *)

val fv : assertion -> var_set
(** Set of free variables of an assertion *)

val rename_variable :
  identifier -> annotated_identifier -> assertion -> assertion
(** Renaming of variables in assertions *)

val replace_var :
  annotated_identifier -> value -> assertion -> assertion Or_error.t
(** Replacement of variable with a value in assertions *)

val subst_var :
  annotated_identifier -> typed_expr -> assertion -> assertion Or_error.t
(** Substitution of variable with an expression in assertions *)

val replace_distr :
  annotated_identifier -> distribution -> assertion -> assertion Or_error.t
(** Replaces a distribution variable with a distribution in assertions *)
