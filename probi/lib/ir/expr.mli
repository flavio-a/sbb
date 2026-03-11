(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

type expr_un_op = Not | First | Second [@@deriving eq, show]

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
[@@deriving eq, show]

type expr =
  | Id of Types.annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * typed_expr
  | Binop of expr_bin_op * typed_expr * typed_expr
  | TernaryOp of typed_expr * typed_expr * typed_expr
  | MarginalEq of
      Distribution.distribution * int list * Distribution.distribution
  | ProbOf of Distribution.distribution * Program_states.value
[@@deriving eq, show]

and typed_expr = { expr : expr; tau : Types.basic_var_type }
[@@deriving eq, show]

val is_id : typed_expr -> Types.annotated_identifier option
val is_valb : typed_expr -> bool option

val split_sure : typed_expr -> typed_expr list
(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure in smaller expressions.
    Effectively, it produces a list of typed expressions. *)

val normalize_equalities : typed_expr -> typed_expr
(** Normalizes equalities. Normalized equalities have identifiers on the left
    first and sorted lexicografically. *)

val simplify_expr : typed_expr -> typed_expr
(** Simplify expressions. *)
