(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Types
open Distribution

type expr_un_op = Not | First | Second

val equal_expr_un_op : expr_un_op -> expr_un_op -> bool
val pp_expr_un_op : Format.formatter -> expr_un_op -> unit
val show_expr_un_op : expr_un_op -> string

type expr_bin_op =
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
val pp_expr_bin_op : Format.formatter -> expr_bin_op -> unit
val show_expr_bin_op : expr_bin_op -> string

type expr =
  | Id of annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * typed_expr
  | Binop of expr_bin_op * typed_expr * typed_expr
  | TernaryOp of typed_expr * typed_expr * typed_expr
  | MarginalsEq of distribution * int list * distribution

and typed_expr = { expr : expr; tau : Types.basic_var_type }

val equal_expr : expr -> expr -> bool
val equal_typed_expr : typed_expr -> typed_expr -> bool
val pp_expr : Format.formatter -> expr -> unit
val show_expr : expr -> string
val pp_typed_expr : Format.formatter -> typed_expr -> unit
val show_typed_expr : typed_expr -> string
