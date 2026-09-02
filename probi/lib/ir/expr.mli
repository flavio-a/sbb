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

val equal_expr_un_op : expr_un_op -> expr_un_op -> bool
val pp_expr_un_op : Stdlib.Format.formatter -> expr_un_op -> unit
val show_expr_un_op : expr_un_op -> string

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

val equal_expr_bin_op : expr_bin_op -> expr_bin_op -> bool
val pp_expr_bin_op : Stdlib.Format.formatter -> expr_bin_op -> unit
val show_expr_bin_op : expr_bin_op -> string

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

type expr = distribution gen_expr
type typed_expr = distribution gen_typed_expr

val equal_expr : expr -> expr -> bool
val pp_expr : Stdlib.Format.formatter -> expr -> unit
val show_expr : expr -> string
val equal_typed_expr : typed_expr -> typed_expr -> bool
val pp_typed_expr : Stdlib.Format.formatter -> typed_expr -> unit
val show_typed_expr : typed_expr -> string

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
(** Normalizes equalities. Normalized equalities have identifiers on the left
    first and sorted lexicografically. *)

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
(** Renaming of variables in expressions *)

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

val subst_var_distribution :
  annotated_identifier -> typed_expr -> distribution -> distribution Or_error.t
(** Substitution of variable with an expression in distributions.

    This fails is the variable appears in the distribution and the replacement
    expression is not a value because distributions can't contain expressions.
*)

val are_expr_equal : typed_expr -> typed_expr -> bool
(** Decides whether two expressions e1 and e2 are equal, syntactically. *)
