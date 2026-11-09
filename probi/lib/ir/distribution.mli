(** Internal representation (IR) for distributions *)

open Types
open Program_states
open Freevars
open Base

type distribution =
  | BernoulliF of float
  | BernoulliI of annotated_identifier
  | Uniform of int_bound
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

val has_mass_one : distribution -> bool
(** Whether [mu] is known to have total mass one, so that a factor of a product
    that a push-forward does not read can be integrated out of it. [U(n)] has
    mass one only for [n > 0]: its support is empty otherwise. A distribution
    variable is taken to range over probability distributions. *)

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

val proj :
  Expr_gen.expr_un_op -> 'd Expr_gen.typed_expr -> 'd Expr_gen.typed_expr
(** [proj op x] is [x] projected on component [op] ([First]/[Second]), typed off
    [x]'s own pair type. Fails when [x] is not pair-typed, or on [Not]. *)

val fresh_binder :
  prefix:string -> distribution -> identifier * 'd Expr_gen.typed_expr
(** [fresh_binder ~prefix mu] is [(x, x_expr)]: a name [x] derived from [prefix]
    and fresh with respect to [mu], and [x_expr], the variable [x] as an
    expression, qualified [VarBind] and typed with [mu]'s output type. That is
    the binder of a [Bind] over [mu] as {!mk_bind} wants it: [x] is what to pass
    to {!mk_bind}, [x_expr] what to build the body from. *)

val bind_of_marginal :
  distribution -> int list -> identifier * distribution * Expr_gen.pure_expr
(** [bind_of_marginal mu idx_list] is [Marginal (mu, idx_list)] spelled as a
    push-forward: the binder, [mu], and the body selecting the leaves of the
    binder numbered by [idx_list], in that order, packed right-nested as
    {!Types.pack_list_type} packs the marginal's output type and
    {!support_of_finite_distribution} its support. So the order of [idx_list]
    matters, and [Marginal (mu, [1; 0])] is the swap. This is what defines a
    marginal for [Smtencoding.Encode_distributions]. *)

val simplify_distribution : distribution -> distribution
(** Syntactic simplification, bottom-up and to a fixpoint at each node. Cheap:
    no SMT, only the shapes of bodies and ⊗-trees are looked at. Every rewrite
    shrinks the nesting of [Bind]s, the body under one or the ⊗-tree it binds
    over, so it terminates.

    On a [Bind (x, mu, e)], in this order:
    - [mu = Bind (y, nu, f)]: flattened to [Bind (y, nu, e[x := f])], the body
      of the inner one substituted into the outer one;
    - [e = x]: [mu];
    - [mu] a ⊗-tree with [DeltaI]/[DeltaV] factors, [e] reading [x]: the Diracs
      substituted into [e] as the variable/value they carry, bound over the tree
      pruned to the other factors, or over [U(1)] when none is left. Exact:
      nothing is integrated out;
    - [mu = mu1 ⊗ mu2] and [e = (e1, e2)] with [e1/e2] reads from [mu1/mu2]
      only: [Bind (x1, mu1, e1) ⊗ Bind (x2, mu2, e2)], each half over the ⊗-tree
      pruned to the factors it reads -- the source is a product, so the halves
      are independent. Simplified again, this is how a tuple of projections over
      a product becomes the product of the factors it selects, in the tuple's
      own order and nesting. A source that is not a product is left alone: the
      swap of a correlated pair is not a product. Factors neither half reads are
      dropped, so the split needs them to satisfy {!has_mass_one};
    - [mu] a product and [e] a projection path of the binder onto a subtree of
      it: that subtree, when the factors outside it satisfy {!has_mass_one};
    - [e] is a tuple of projection paths of the binder, no leaf twice, with the
      type a marginal packs: [Marginal (mu, idx_list)] -- the inverse of
      {!bind_of_marginal}. Refused when the nesting of [e] differs from the
      marginal's right-nested packing, since that would change the type;
    - [mu] a product and [e] reads some but not all of its factors, the others
      satisfying {!has_mass_one}: the Bind over the ⊗-tree pruned to the factors
      [e] reads, as the others integrate out;
    - [e] does not mention [x] and [mu] satisfies {!has_mass_one}: the Dirac on
      [e] -- [DeltaV] when [e] is a value, [DeltaI] when it is a variable, and
      otherwise the Bind of [e] over [U(1)], a placeholder source of mass one,
      for lack of a Dirac on expressions in the IR.

    On a [Marginal (mu, idx_list)]:
    - every leaf in order, with [mu]'s own type: [mu];
    - [mu] a marginal: the composed selection;
    - [mu] a product and the selection inside one factor: the marginal of that
      factor, when the other satisfies {!has_mass_one}; one leaf of the first
      factor followed by leaves of the second: the product of the two marginals
      (that is the only selection across the factors which packs as the product
      does). *)
