(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Types
open Base

(* Binary operators between arithmetic expressions *)
type aexpr_bin_op =
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
[@@deriving eq, show { with_path = false }]

(* Comparison operators between arithmetic expressions *)
type aexpr_comp_op =
  | Equal [@printer fun fmt () -> fprintf fmt "="]
  | NotEqual [@printer fun fmt () -> fprintf fmt "≠"]
  | LessOrEqual [@printer fun fmt () -> fprintf fmt "≤"]
  | LessThan [@printer fun fmt () -> fprintf fmt "<"]
  | GreaterOrEqual [@printer fun fmt () -> fprintf fmt "≥"]
  | GreaterThan [@printer fun fmt () -> fprintf fmt ">"]
[@@deriving eq, show { with_path = false }]

(* Arithmetic expressions *)
type aexpr =
  | Id of annotated_identifier [@printer fun fmt id -> fprintf fmt "%s" id.id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Binop of aexpr_bin_op * typed_aexpr * typed_aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1.expr) (show_aexpr_bin_op op)
            (show_aexpr a2.expr)]
[@@deriving eq, show { with_path = false }]

and typed_aexpr = { expr : aexpr; tau : basic_var_type }
[@@deriving eq, show { with_path = false }]

(* Boolean expressions *)
and bexpr =
  | Comparison of aexpr_comp_op * typed_aexpr * typed_aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1.expr) (show_aexpr_comp_op op)
            (show_aexpr a2.expr)]
  | BAnd of bexpr * bexpr
      [@printer
        fun fmt (b1, b2) ->
          fprintf fmt "%s ∧ %s" (show_bexpr b1) (show_bexpr b2)]
  | BOr of bexpr * bexpr
      [@printer
        fun fmt (b1, b2) ->
          fprintf fmt "%s ∨ %s" (show_bexpr b1) (show_bexpr b2)]
[@@deriving eq, show { with_path = false }]

(* Distributions *)
type distribution =
  | BernoulliF of float [@printer fun fmt p -> fprintf fmt "Ber(%.2f)" p]
  | BernoulliI of annotated_identifier
      [@printer fun fmt x -> fprintf fmt "Ber(%s)" x.id]
  | Uniform of int [@printer fun fmt n -> fprintf fmt "U(%n)" n]
  | Id of annotated_identifier [@printer fun fmt d -> fprintf fmt "%s" d.id]
[@@deriving eq, show { with_path = false }]

type indexed_aexpr = typed_aexpr * int [@@deriving eq]

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr =
  | Comparison of aexpr_comp_op * indexed_aexpr * indexed_aexpr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr
[@@deriving eq]
