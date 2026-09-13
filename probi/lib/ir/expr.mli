(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information.

    This module is {!Expr_gen} instantiated at [Distribution.distribution]. The
    types are re-exported at full arity ([gen_expr]/[gen_typed_expr]) so that
    [open Ir.Expr] brings the constructors into scope, then specialized to the
    monomorphic [expr]/[typed_expr] used throughout the solver. *)

open Types
open Program_states
open Freevars
open Distribution
open Base

type expr_un_op = Expr_gen.expr_un_op = Not | First | Second
[@@deriving eq, show]

type expr_bin_op = Expr_gen.expr_bin_op =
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

type 'd gen_expr = 'd Expr_gen.expr =
  | Id of Types.annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * 'd gen_typed_expr
  | Binop of expr_bin_op * 'd gen_typed_expr * 'd gen_typed_expr
  | TernaryOp of 'd gen_typed_expr * 'd gen_typed_expr * 'd gen_typed_expr
  | DistributionEq of 'd * 'd
  | ProbOf of 'd * value

and 'd gen_typed_expr = 'd Expr_gen.typed_expr = {
  expr : 'd gen_expr;
  tau : basic_var_type;
}

type expr = distribution gen_expr [@@deriving eq, show]
type typed_expr = distribution gen_typed_expr [@@deriving eq, show]

val distr_ops : distribution Expr_gen.d_ops
(** How to look inside the distribution slot, for callers that need to drive one
    of {!Expr_gen}'s generic traversals themselves. *)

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

val is_id : typed_expr -> annotated_identifier option
val is_valb : typed_expr -> bool option
val is_equality : typed_expr -> (typed_expr * typed_expr) option
val is_distribution_eq : typed_expr -> (distribution * distribution) option

val split_and : typed_expr -> typed_expr list
(** Splits an expresison b in a list of exprs that are conjoined in b. *)

val le_identifiers_kind : annotated_identifier -> annotated_identifier -> bool

val normalize_equalities : typed_expr -> typed_expr
(** Puts the two sides of every equality in canonical order: an identifier first
    (making it a definitional equality, which [Replacements.is_def_eq] looks
    for), two identifiers ranked by {!le_identifiers_kind}, and otherwise an
    arbitrary but deterministic structural order -- so that a fact and the same
    fact written the other way round normalize to one expression. *)

val recompute_types : typed_expr -> typed_expr
(** Recompute types of compound expressions to get tighter bounds on integers.
*)

val simplify_expr : typed_expr -> typed_expr
(** Simplify expressions. *)

val fv_expr : typed_expr -> var_set
(** The set of variables in an expression. *)

val fv_annotated_expr : typed_expr -> annotated_identifier list
(** The set of variables in an expression, annotated *)

val typed_expr_of_value : value -> typed_expr
(** Transforms a value in a typed expression *)

val value_of_typed_expr : typed_expr -> value Option.t
(** Transforms a typed expression in a value (or fails) *)

val rename_var_expr :
  identifier -> annotated_identifier -> typed_expr -> typed_expr
(** Renaming of variables in expressions. Every occurrence of the old variable
    becomes the given annotated identifier, so this also re-annotates a variable
    when the two names are the same. *)

val alpha_rename_expr : identifier -> identifier -> typed_expr -> typed_expr
(** [alpha_rename_expr x z] renames [x] to [z], keeping each occurrence's
    annotation. The identity when [x] and [z] are the same name. *)

val replace_var_expr :
  annotated_identifier -> value -> typed_expr -> typed_expr Or_error.t
(** Replacement of variable with a value in expressions *)

val subst_var_expr :
  annotated_identifier -> typed_expr -> typed_expr -> typed_expr Or_error.t
(** Substitution of variable with an expression in expressions *)

val replace_distr_expr :
  annotated_identifier -> distribution -> typed_expr -> typed_expr Or_error.t
(** Replaces a distribution variable with a distribution in expressions *)

val replace_subexpression :
  typed_expr -> annotated_identifier -> typed_expr -> typed_expr option
(** Replaces a subexpression with a variable in a main expression. It returns
    the new main expression, or none if the subexpression doesn't appear in the
    main expression. *)

val replace_subexpressions :
  (typed_expr * typed_expr) list -> typed_expr -> typed_expr * bool
(** Rewrites several subexpressions at once, top-down so the largest match wins,
    returning whether anything was replaced. See
    {!Expr_gen.replace_subexpressions}. *)

val pure_of_typed_expr : typed_expr -> Expr_gen.pure_expr option
(** Views an expression as an {!Expr_gen.pure_expr}, ie. one that provably
    mentions no distribution -- what the body of a [Distribution.Bind] is made
    of.

    Partial by construction: [None] exactly when [e] contains a [DistributionEq]
    or a [ProbOf], the only two constructors holding a distribution. Everything
    else is the identity up to the type index.

    Note this says nothing about the *variables* in [e]: an expression over
    program variables converts fine here, and it is [Distribution.mk_bind] that
    rejects it. *)

val typed_expr_of_pure : Expr_gen.pure_expr -> typed_expr
(** The other direction, and total: [Expr_gen.nothing] is empty, so a
    [pure_expr] is already an [expr] that happens to have no distribution in it.
    Use it to hand a [Distribution.Bind] body to something that works on
    ordinary expressions. *)

val subst_var_distribution :
  annotated_identifier -> typed_expr -> distribution -> distribution Or_error.t
(** Substitution of variable with an expression in distributions.

    This fails is the variable appears in the distribution and the replacement
    expression is not a value because distributions can't contain expressions.
*)

val are_expr_equal : typed_expr -> typed_expr -> bool
(** Decides whether two expressions e1 and e2 are equal, syntactically. *)
