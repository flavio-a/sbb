(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show]

(* Basic (ie. not distributions) types of variables *)
type basic_var_type =
  | TBoolean [@printer fun fmt () -> fprintf fmt "Bool"]
  | TInteger [@printer fun fmt () -> fprintf fmt "Int"]
  | TReal [@printer fun fmt () -> fprintf fmt "Real"]
[@@deriving eq, show { with_path = false }]

(* Type of variables *)
type var_type =
  | TBasic of basic_var_type [@printer fun fmt t -> pp_basic_var_type fmt t]
  | TDistribution of basic_var_type
      [@printer
        fun fmt t ->
          fprintf fmt "Distr(";
          pp_basic_var_type fmt t;
          fprintf fmt ")"]
[@@deriving eq, show { with_path = false }]

(* Binary operators between arithmetic expressions *)
type aexpr_bin_op =
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
  | Equal [@printer fun fmt () -> fprintf fmt "="]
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

(** Qualifier for variables

    - VarProgram describes program variables
    - VarUniversal describes universally quantified variables. The bexpr
      constrains the universe of the variable
    - VarSelfConstraint is used to reference a variable inside its own universal
      constraint *)
type var_qualifier =
  | VarProgram
  | VarUniversal of bexpr
  | VarExistential
  | VarConditioning
  | VarSelfConstraint
[@@deriving eq, show { with_path = false }]

and annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

and annotated_identifier = { id : identifier; tau : annotated_var_type }
[@@deriving eq, show]

(* Arithmetic expressions *)
and aexpr =
  | Id of annotated_identifier [@printer fun fmt id -> fprintf fmt "%s" id.id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Binop of aexpr_bin_op * typed_aexpr * typed_aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1.expr) (show_aexpr_bin_op op)
            (show_aexpr a2.expr)]
  | TernaryOp of typed_aexpr * typed_aexpr * typed_aexpr
      [@printer
        fun fmt (ag, a1, a2) ->
          fprintf fmt "%s ? %s : %s" (show_aexpr ag.expr) (show_aexpr a1.expr)
            (show_aexpr a2.expr)]
[@@deriving eq, show { with_path = false }]

and typed_aexpr = { expr : aexpr; tau : basic_var_type }
[@@deriving eq, show { with_path = false }]

(* Boolean expressions *)
and bexpr =
  | BTrue [@printer fun fmt () -> fprintf fmt "True"]
  | Comparison of aexpr_comp_op * typed_aexpr * typed_aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1.expr) (show_aexpr_comp_op op)
            (show_aexpr a2.expr)]
  | BNot of bexpr [@printer fun fmt b -> fprintf fmt "¬(%s)" (show_bexpr b)]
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

type 'a definitions = (identifier, 'a) List.Assoc.t
type variables_types = annotated_var_type definitions
