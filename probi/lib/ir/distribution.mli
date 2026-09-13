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
  | Bind of identifier * distribution * Expr_gen.pure_expr
      (** [Bind (x, mu, e)] is the distribution of [e] when [x] is bound to the
          output of [mu]: monadic bind, ie. the push-forward of [mu] along
          [fun x -> e].

          This is the only binder in [distribution], and [equal_distribution] is
          α-aware on it accordingly.

          The body is an {!Expr_gen.pure_expr}, so it cannot mention another
          distribution: distributions stay first order, and evaluating one never
          recurses back into distribution evaluation.

          Pattern-match on this constructor freely, but build one with
          {!mk_bind}, which enforces the invariants the rest of this module
          assumes. *)
  | Id of annotated_identifier
[@@deriving show]

val equal_distribution : distribution -> distribution -> bool
(** Equality of distributions, α-aware on {!Bind}: two binds that differ only in
    the name of their bound variable are equal. *)

val equal_bind_bodies :
  identifier -> Expr_gen.pure_expr -> identifier -> Expr_gen.pure_expr -> bool
(** [equal_bind_bodies x1 e1 x2 e2] is α-equivalence of two {!Bind} bodies under
    their respective binders. Exposed for callers that compare the bodies of two
    binds without comparing the distributions they range over. *)

val mk_bind :
  identifier -> distribution -> Expr_gen.pure_expr -> distribution Or_error.t
(** [mk_bind x mu e] builds [Bind (x, mu, e)], checking that

    - {e every} occurrence of [x] in [e] is qualified [VarBind] and annotated
      with a type that {!Types.contains_type} [mu]'s output type. Containment
      rather than equality: the binder is substituted with each value of
      [supp(mu)], so its annotation has to be wide enough to hold them, and a
      wider one costs nothing. Every occurrence rather than one of them: the
      annotations of two occurrences can disagree, and substitution reaches
      occurrences one at a time, so an unchecked one would survive substitution
      as a variable that is free in the result and indistinguishable from a
      genuine one.
    - [e] mentions no program variable. A distribution's probabilities must not
      depend on the program state. Quantified variables are fine, as they are
      deterministic.

    It also α-renames [x] if it would shadow a free variable of [mu].

    These are the invariants the rest of the module relies on, and it relies on
    them without re-checking: {!subst_bind_body} reads the binder's annotation
    off an arbitrary occurrence, and
    [Smtencoding.Encode_distributions.probability_of_outcome] fails outright if
    the substitution it drives does not go through. Build a [Bind] through this
    function, never with the constructor. *)

val subst_bind_body :
  identifier -> Expr_gen.pure_expr -> value -> Expr_gen.pure_expr Or_error.t
(** [subst_bind_body x e v] substitutes [v] for the bound variable of a [Bind]
    body and simplifies. The result still mentions whatever other free variables
    [e] had. *)

val eval_bind_body : identifier -> Expr_gen.pure_expr -> value -> value option
(** [eval_bind_body x e v] is {!subst_bind_body} followed by reading a value off
    the result, or [None] when it does not reduce to one -- either because [e]
    mentions free variables besides [x], or because the substitution failed.
    [None] means "unknown", never "impossible". *)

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
(** Renaming of variables in distributions. Every occurrence of the old variable
    becomes the given annotated identifier, so this also re-annotates a variable
    when the two names are the same. *)

val alpha_rename_distribution :
  identifier -> identifier -> distribution -> distribution
(** [alpha_rename_distribution x z] renames [x] to [z], keeping each
    occurrence's annotation. The identity when [x] and [z] are the same name. *)

val replace_var_distribution :
  annotated_identifier -> value -> distribution -> distribution Or_error.t
(** Replacement of variables with values in distributions *)

val replace_distr_distribution :
  annotated_identifier ->
  distribution ->
  distribution ->
  distribution Or_error.t
(** Replaces a distribution variable with a distribution in distributions *)
