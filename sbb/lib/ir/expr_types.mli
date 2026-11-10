(** The expression types of the IR, parameterized over whatever fills the
    "distribution" slot, together with their printers.

    Only the types live here; every traversal is in {!Expr_gen}, which
    re-exports these types with their constructors. The split lets a module
    pattern-match on expressions and still be called from
    {!Expr_gen.simplify_expr} -- the domain-specific rewrites under
    [expr_simplifications/] depend on this module, and [Expr_gen] on them. *)

open Types
open Program_states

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

type 'd expr =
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

and 'd typed_expr = { expr : 'd expr; tau : basic_var_type }
[@@deriving eq, show]

(** The empty type, used to instantiate {!expr} at "no distribution at all". *)
type nothing = | [@@deriving eq, show]

type pure_expr = nothing typed_expr [@@deriving eq, show]
