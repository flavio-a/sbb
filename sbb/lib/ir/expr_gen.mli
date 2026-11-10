(** Internal representation (IR) for expressions, parameterized over whatever
    fills the "distribution" slot. The types themselves are defined in
    {!Expr_types} and re-exported here; this module holds the traversals.

    Expressions are internally annotated with types and some other useful
    information.

    The parameter ['d] exists so that this type can be instantiated twice:
    - at [Distribution.distribution], giving the [Expr.typed_expr] used
      everywhere in the solver;
    - at the empty type {!nothing}, giving {!pure_expr} -- an expression that
      *provably* mentions no distribution, which is what the body of a
      [Distribution.Bind] is made of.

    That second instantiation is the whole point: it keeps distributions first
    order (a distribution can never contain another distribution through an
    expression) while sharing one copy of the traversals, instead of maintaining
    a duplicated distribution-free expression type.

    Traversals that treat [DistributionEq]/[ProbOf] as opaque leaves need
    nothing extra. The ones that must look *into* the ['d] slot take a {!d_ops}
    record as their first argument, rather than a pile of labelled arguments;
    [Expr] and [Distribution] each build one and partially apply everything
    once, so their callers never see it. *)

open Types
open Program_states
open Freevars
open Base

(** {1 Types}

    Defined in {!Expr_types} and re-exported here with their constructors, so
    that [open Ir.Expr_gen] brings them into scope. *)

type expr_un_op = Expr_types.expr_un_op = Not | First | Second
[@@deriving eq, show]

type expr_bin_op = Expr_types.expr_bin_op =
  | Plus
  | Minus
  | Times
  | And
  | Or
  | Xor
  | Mod
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan
  | Comma
[@@deriving eq, show]

type 'd expr = 'd Expr_types.expr =
  | Id of annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * 'd typed_expr
  | Binop of expr_bin_op * 'd typed_expr * 'd typed_expr
  | TernaryOp of 'd typed_expr * 'd typed_expr * 'd typed_expr
  | DistributionEq of 'd * 'd
  | ProbOf of 'd * value
[@@deriving eq, show]

and 'd typed_expr = 'd Expr_types.typed_expr = {
  expr : 'd expr;
  tau : basic_var_type;
}
[@@deriving eq, show]

(** The empty type, used to instantiate {!expr} at "no distribution at all". *)
type nothing = Expr_types.nothing = | [@@deriving eq, show]

(** An expression that provably contains no distribution. *)
type pure_expr = Expr_types.pure_expr [@@deriving eq, show]
(** An expression that provably contains no distribution. *)

type 'd d_ops = {
  fv_d : 'd -> var_set;
  fv_annotated_d : 'd -> annotated_identifier list;
  equal_d : 'd -> 'd -> bool;
  normalize_d_eq : 'd -> 'd -> 'd * 'd;
      (** Orders the two sides of a [DistributionEq] so the definiendum comes
          first. See {!normalize_equalities}. *)
  rename_var_d : identifier -> annotated_identifier -> 'd -> 'd;
  alpha_rename_d : identifier -> identifier -> 'd -> 'd;
  replace_var_d : annotated_identifier -> value -> 'd -> 'd Or_error.t;
  replace_distr_d : annotated_identifier -> 'd -> 'd -> 'd Or_error.t;
}
(** The operations on the ['d] slot needed by the traversals below. *)

val pure_ops : nothing d_ops
(** {!d_ops} at {!nothing}: every field is unreachable, since no value of type
    [nothing] exists. *)

(** {1 Traversals that never look inside the ['d] slot} *)

val are_same_type : basic_var_type -> basic_var_type -> unit Or_error.t
(** Checks that two types are the same (see [Types.is_same_type]), failing with
    an explanatory error otherwise *)

val get_unop_result_type :
  expr_un_op -> basic_var_type -> basic_var_type Or_error.t
(** Given an operation and the type of the operand, computes the type of the
    result *)

val get_binop_result_type :
  expr_bin_op -> basic_var_type -> basic_var_type -> basic_var_type Or_error.t
(** Given an operation and the types of the two operands, computes the type of
    the result *)

val is_id : 'd typed_expr -> annotated_identifier option
val is_valb : 'd typed_expr -> bool option
val is_vali : 'd typed_expr -> int option
val is_equality : 'd typed_expr -> ('d typed_expr * 'd typed_expr) option
val is_distribution_eq : 'd typed_expr -> ('d * 'd) option

val split_and : 'd typed_expr -> 'd typed_expr list
(** Splits an expresison b in a list of exprs that are conjoined in b. *)

val le_identifiers_kind : annotated_identifier -> annotated_identifier -> bool
(** Sorts two identifiers so the left one is the one to be defined in terms of
    the right one. *)

val typed_expr_of_value : value -> 'd typed_expr
(** Transforms a value in a typed expression *)

val value_of_typed_expr : 'd typed_expr -> value option
(** Transforms a typed expression in a value (or fails) *)

val recompute_types : 'd typed_expr -> 'd typed_expr
(** Recompute types of compound expressions to get tighter bounds on integers.
*)

val occurrences_expr : identifier -> 'd typed_expr -> annotated_identifier list
(** Every occurrence of the given identifier, in traversal order and not
    deduplicated.

    {!fv_annotated_expr} collapses occurrences by name, assuming every
    occurrence of a variable carries the same annotation. *)

(** {1 Traversals that do} *)

val normalize_equalities : 'd d_ops -> 'd typed_expr -> 'd typed_expr
(** Puts the two sides of every equality in canonical order: an identifier first
    (making it a definitional equality, which [Replacements.is_def_eq] looks
    for), two identifiers ranked by {!le_identifiers_kind}, and otherwise an
    arbitrary but deterministic structural order -- so that a fact and the same
    fact written the other way round normalize to one expression. *)

val simplify_expr : 'd d_ops -> 'd typed_expr -> 'd typed_expr
(** Simplify expressions. *)

val fv_expr : 'd d_ops -> 'd typed_expr -> var_set
(** The set of variables in an expression. *)

val fv_annotated_expr : 'd d_ops -> 'd typed_expr -> annotated_identifier list
(** The set of variables in an expression, annotated *)

val rename_var_expr :
  'd d_ops ->
  identifier ->
  annotated_identifier ->
  'd typed_expr ->
  'd typed_expr
(** Renaming of variables in expressions. Every occurrence of the old variable
    becomes the given annotated identifier, so this also re-annotates a variable
    when the two names are the same. *)

val alpha_rename_expr :
  'd d_ops -> identifier -> identifier -> 'd typed_expr -> 'd typed_expr
(** [alpha_rename_expr ops x z] renames [x] to [z], keeping each occurrence's
    annotation. The identity when [x] and [z] are the same name, so callers that
    only rename when a fresh name was needed need not check. *)

val replace_var_expr :
  'd d_ops ->
  annotated_identifier ->
  value ->
  'd typed_expr ->
  'd typed_expr Or_error.t
(** Replacement of variable with a value in expressions *)

val subst_var_expr :
  'd d_ops ->
  annotated_identifier ->
  'd typed_expr ->
  'd typed_expr ->
  'd typed_expr Or_error.t
(** Substitution of variable with an expression in expressions *)

val replace_distr_expr :
  'd d_ops ->
  annotated_identifier ->
  'd ->
  'd typed_expr ->
  'd typed_expr Or_error.t
(** Replaces a distribution variable with a distribution in expressions *)

val replace_subexpression :
  'd d_ops ->
  'd typed_expr ->
  annotated_identifier ->
  'd typed_expr ->
  'd typed_expr option
(** Replaces a subexpression with a variable in a main expression. It returns
    the new main expression, or none if the subexpression doesn't appear in the
    main expression. *)

val replace_subexpressions :
  'd d_ops ->
  ('d typed_expr * 'd typed_expr) list ->
  'd typed_expr ->
  'd typed_expr * bool
(** [replace_subexpressions ops rewrites e] rewrites [e] with a set of (pattern,
    replacement) pairs at once, returning the result and whether anything was
    replaced.

    Two differences from {!replace_subexpression}, both of which is why it is a
    separate function rather than an iteration of that one:
    - the replacement is an arbitrary expression, not just a variable;
    - the traversal is *top-down*, so when [rewrites] contains nested patterns
      the largest match wins and its subterms are not visited again. Replacing
      [(a, b)] leaves no [a] behind for a later [a -> _] pair to find.

    Patterns are compared with the same syntactic equality
    {!replace_subexpression} uses, [equal_typed_expr] -- not the
    simplify-then-compare {!are_expr_equal}. When two patterns both match a
    node, the first in the list wins.

    No type checking is done on the pairs: unlike {!replace_subexpression},
    which can compare a subexpression's type against a variable's annotation,
    here it is the caller who knows that a replacement stands for its pattern.
*)

val are_expr_equal : 'd d_ops -> 'd typed_expr -> 'd typed_expr -> bool
(** Decides whether two expressions e1 and e2 are equal, syntactically. *)

(** {1 Specializations at {!nothing}}

    For the body of a [Distribution.Bind]. Each is the corresponding traversal
    above applied to {!pure_ops}. *)

val normalize_equalities_pure : pure_expr -> pure_expr
val simplify_expr_pure : pure_expr -> pure_expr
val fv_pure_expr : pure_expr -> var_set
val fv_annotated_pure_expr : pure_expr -> annotated_identifier list

val rename_var_pure_expr :
  identifier -> annotated_identifier -> pure_expr -> pure_expr

val alpha_rename_pure_expr : identifier -> identifier -> pure_expr -> pure_expr

val replace_var_pure_expr :
  annotated_identifier -> value -> pure_expr -> pure_expr Or_error.t

val subst_var_pure_expr :
  annotated_identifier -> pure_expr -> pure_expr -> pure_expr Or_error.t

val are_pure_expr_equal : pure_expr -> pure_expr -> bool
