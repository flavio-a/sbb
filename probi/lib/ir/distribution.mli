(** Internal representation (IR) for distributions *)

open Types
open Program_states
open Freevars
open Base

type distribution =
  | BernoulliF of float
  | BernoulliI of annotated_identifier
  | Uniform of int
  | DeltaV of value
  | DeltaI of annotated_identifier
  | IndepProd of distribution * distribution
  | Marginal of distribution * int list
  | Id of annotated_identifier
[@@deriving eq, show]

type finite_distribution_support =
  | FSBoolean of (bool * bool)
      (** first is whether false is in the support, second is whether true is *)
  | FSInteger of int list  (** the list contains all integers in the support *)
  | FSPair of finite_distribution_support * finite_distribution_support
[@@deriving eq]

type infinite_distribution_support = IntegerI | RealI [@@deriving eq]

type distribution_support =
  | Finite of finite_distribution_support
  | Infinite of infinite_distribution_support
[@@deriving eq]

val is_distribution_id : distribution -> annotated_identifier option

val flatten_finite_distribution_support :
  finite_distribution_support -> finite_distribution_support list

val output_type_of_distribution : distribution -> basic_var_type
(** The output type of a distribution. *)

val support_of_distribution_type : var_type -> distribution_support
(** Support of a distribution type (best-effor over-approximation) *)

val support_of_finite_distribution_type :
  basic_var_type -> finite_distribution_support Or_error.t
(** Support of a finite distribution type (best-effor over-approximation) *)

val support_of_distribution : distribution -> distribution_support
(** Support of a distribution *)

val support_of_finite_distribution :
  distribution -> finite_distribution_support Or_error.t
(** Support of a finite distribution *)

val all_support : finite_distribution_support -> Program_states.value list
(** The list of all values in a finite distribution support *)

val size_support : finite_distribution_support -> int
(** Size of a finite support. It is guaranteed that
    [size_support supp == List.length (all_support supp)] *)

val nth_support : finite_distribution_support -> int -> Program_states.value
(** n-th value in the support, as sorted in all_support. It is guaranteed that
    [nth_support supp i == List.nth_exn (all_support supp) i] *)

val is_finite_support : distribution -> bool

val fv_distribution : distribution -> var_set
(** Free variables of a distribution *)

val get_distr_evars : distribution -> annotated_identifier list
(** Gets the list of existential variables in a distribution. *)

val fv_annotated_distribution : distribution -> annotated_identifier list
(** The set of variables in a distribution, annotated *)

val rename_var_distribution :
  identifier -> annotated_identifier -> distribution -> distribution
(** Renaming of variables in distributions *)

val replace_var_distribution :
  annotated_identifier -> value -> distribution -> distribution Or_error.t
(** Replacement of variables with values in distributions *)

val replace_distr_distribution :
  annotated_identifier ->
  distribution ->
  distribution ->
  distribution Or_error.t
(** Replaces a distribution variable with a distribution in distributions *)
