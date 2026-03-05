open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show { with_path = false }]

(* Unary operators between arithmetic expressions *)
type aexpr_un_op =
  | First [@printer fun fmt () -> fprintf fmt "fst"]
  | Second [@printer fun fmt () -> fprintf fmt "snd"]
[@@deriving eq, show { with_path = false }]

(* Binary operators between arithmetic expressions *)
type aexpr_bin_op =
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | And [@printer fun fmt () -> fprintf fmt "∧"]
  | Or [@printer fun fmt () -> fprintf fmt "∨"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
  | Comma [@printer fun fmt () -> fprintf fmt ","]
[@@deriving eq, show { with_path = false }]

(* Arithmetic expressions *)
type aexpr =
  | Id of identifier [@printer fun fmt id -> fprintf fmt "%s" id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Unop of aexpr_un_op * aexpr
      [@printer
        fun fmt (op, a) ->
          fprintf fmt "%s(%s)" (show_aexpr_un_op op) (show_aexpr a)]
  | Binop of aexpr_bin_op * aexpr * aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1) (show_aexpr_bin_op op)
            (show_aexpr a2)]
  | TernaryOp of aexpr * aexpr * aexpr
      [@printer
        fun fmt (ag, a1, a2) ->
          fprintf fmt "%s ? %s : %s" (show_aexpr ag) (show_aexpr a1)
            (show_aexpr a2)]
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

(* Distributions *)
type distribution =
  | BernoulliF of float [@printer fun fmt p -> fprintf fmt "Ber(%.2f)" p]
  | BernoulliI of identifier [@printer fun fmt x -> fprintf fmt "Ber(%s)" x]
  | Uniform of int [@printer fun fmt n -> fprintf fmt "U(%n)" n]
  | Id of identifier [@printer fun fmt d -> fprintf fmt "%s" d]
[@@deriving eq, show { with_path = false }]

(* Boolean expressions *)
type bexpr =
  | BTrue [@printer fun fmt () -> fprintf fmt "True"]
  | Comparison of aexpr_comp_op * aexpr * aexpr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_aexpr a1) (show_aexpr_comp_op op)
            (show_aexpr a2)]
  | BAnd of bexpr * bexpr
      [@printer
        fun fmt (b1, b2) ->
          fprintf fmt "%s ∧ %s" (show_bexpr b1) (show_bexpr b2)]
  | BOr of bexpr * bexpr
      [@printer
        fun fmt (b1, b2) ->
          fprintf fmt "%s ∨ %s" (show_bexpr b1) (show_bexpr b2)]
  | BMarginalEq of distribution * int list * distribution
      [@printer
        fun fmt (mu, idx_list, mu') ->
          fprintf fmt "marginal(%s)[%s] = (%s)" (show_distribution mu)
            (List.map idx_list ~f:Int.to_string |> String.concat ~sep:", ")
            (show_distribution mu')]
[@@deriving eq, show { with_path = false }]

type syntax_basic_type =
  | Boolean [@printer fun fmt () -> fprintf fmt "Bool"]
  | Integer [@printer fun fmt () -> fprintf fmt "Int"]
  | IntegerBounded of int [@printer fun fmt n -> fprintf fmt "Int[%d]" n]
  | Real [@printer fun fmt () -> fprintf fmt "Real"]
  | Pair of syntax_basic_type * syntax_basic_type
      [@printer
        fun fmt (t1, t2) ->
          fprintf fmt "(%s, %s)"
            (show_syntax_basic_type t1)
            (show_syntax_basic_type t2)]
[@@deriving eq, show { with_path = false }]

type syntax_type =
  | Basic of syntax_basic_type
      [@printer fun fmt t -> pp_syntax_basic_type fmt t]
  | Distribution of syntax_basic_type
      [@printer
        fun fmt t ->
          fprintf fmt "Distr(";
          pp_syntax_basic_type fmt t;
          fprintf fmt ")"]
[@@deriving eq, show { with_path = false }]

type indexed_aexpr = aexpr * int [@@deriving eq]

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr =
  | Comparison of aexpr_comp_op * indexed_aexpr * indexed_aexpr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr
[@@deriving eq]

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * syntax_type * assertion
  | Dist of indexed_aexpr * distribution
  | Sure of bexpr * int
  | Conditioning of distribution * identifier * assertion
  | Relational of indexed_bexpr
  | Own of indexed_aexpr
[@@deriving eq]
