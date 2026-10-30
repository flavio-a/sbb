open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show { with_path = false }]

(* Unary operators between expressions *)
type syntax_expr_un_op =
  | First [@printer fun fmt () -> fprintf fmt "fst"]
  | Second [@printer fun fmt () -> fprintf fmt "snd"]
[@@deriving eq, show { with_path = false }]

(* Binary operators between expressions *)
type syntax_expr_bin_op =
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | And [@printer fun fmt () -> fprintf fmt "∧"]
  | Or [@printer fun fmt () -> fprintf fmt "∨"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
  | Comma [@printer fun fmt () -> fprintf fmt ","]
  | Equal [@printer fun fmt () -> fprintf fmt "="]
  | NotEqual [@printer fun fmt () -> fprintf fmt "≠"]
  | LessOrEqual [@printer fun fmt () -> fprintf fmt "≤"]
  | LessThan [@printer fun fmt () -> fprintf fmt "<"]
  | GreaterOrEqual [@printer fun fmt () -> fprintf fmt "≥"]
  | GreaterThan [@printer fun fmt () -> fprintf fmt ">"]
[@@deriving eq, show { with_path = false }]

(* Bound of a bounded integer type or of a uniform distribution *)
type int_bound =
  | BConst of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | BVar of string [@printer fun fmt x -> fprintf fmt "%s" x]
[@@deriving eq, show { with_path = false }]

(* Distributions *)
type distribution =
  | BernoulliF of float [@printer fun fmt p -> fprintf fmt "Ber(%.2f)" p]
  | BernoulliI of identifier [@printer fun fmt x -> fprintf fmt "Ber(%s)" x]
  | Uniform of int_bound
      [@printer fun fmt b -> fprintf fmt "U(%a)" pp_int_bound b]
  | Id of identifier [@printer fun fmt d -> fprintf fmt "%s" d]
[@@deriving eq, show { with_path = false }]

(* Expressions: arithmetic and boolean expressions can be nested arbitrarily.

   Named [syntax_expr] (rather than [expr]) to avoid colliding with
   [Ir.Expr.expr] in scopes that open both modules unqualified. *)
type syntax_expr =
  | Id of identifier [@printer fun fmt id -> fprintf fmt "%s" id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Unop of syntax_expr_un_op * syntax_expr
      [@printer
        fun fmt (op, a) ->
          fprintf fmt "%s(%s)" (show_syntax_expr_un_op op) (show_syntax_expr a)]
  | Binop of syntax_expr_bin_op * syntax_expr * syntax_expr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_syntax_expr a1)
            (show_syntax_expr_bin_op op)
            (show_syntax_expr a2)]
  | TernaryOp of syntax_expr * syntax_expr * syntax_expr
      [@printer
        fun fmt (ag, a1, a2) ->
          fprintf fmt "%s ? %s : %s" (show_syntax_expr ag) (show_syntax_expr a1)
            (show_syntax_expr a2)]
  | MarginalEq of distribution * int list * distribution
      [@printer
        fun fmt (mu, idx_list, mu') ->
          fprintf fmt "marginal(%s)[%s] = (%s)" (show_distribution mu)
            (List.map idx_list ~f:Int.to_string |> String.concat ~sep:", ")
            (show_distribution mu')]
[@@deriving eq, show { with_path = false }]

type syntax_basic_type =
  | Boolean [@printer fun fmt () -> fprintf fmt "Bool"]
  | Integer [@printer fun fmt () -> fprintf fmt "Int"]
  | IntegerBounded of int_bound
      [@printer fun fmt b -> fprintf fmt "Int[%a]" pp_int_bound b]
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

type indexed_expr = syntax_expr * int [@@deriving eq]

(* Boolean expressions that can contain indexed sub-expressions *)
type indexed_bexpr =
  | Comparison of syntax_expr_bin_op * indexed_expr * indexed_expr
  | BAnd of indexed_bexpr * indexed_bexpr
  | BOr of indexed_bexpr * indexed_bexpr
[@@deriving eq]

(* Assertions *)
type assertion =
  | Id of identifier
  | Pure of syntax_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * syntax_type * assertion
  | Dist of indexed_expr * distribution
  | Sure of syntax_expr * int
  | Conditioning of distribution * identifier * assertion
  | Relational of indexed_bexpr
  | Own of indexed_expr
[@@deriving eq]
