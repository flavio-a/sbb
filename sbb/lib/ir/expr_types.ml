(** The expression types of the IR, parameterized over whatever fills the
    "distribution" slot, together with their printers.

    Only the types live here. Every traversal is in {!Expr_gen}, which
    re-exports these types with their constructors so that its users never need
    to name this module. The split exists so that a module can pattern-match on
    expressions *and* be called from {!Expr_gen.simplify_expr}: the
    domain-specific rewrites under [expr_simplifications/] depend on this
    module, and [Expr_gen] depends on them. See {!Expr_gen} for what the ['d]
    parameter is for. *)

open Types
open Program_states

(* Unary operators on expressions *)
type expr_un_op =
  (* Unary operations on numbers and booleans *)
  | Not [@printer fun fmt () -> fprintf fmt "¬"]
  (* Pairs destructors *)
  | First [@printer fun fmt () -> fprintf fmt "fst"]
  | Second [@printer fun fmt () -> fprintf fmt "snd"]
[@@deriving eq, show { with_path = false }]

(* Binary operators on expressions *)
type expr_bin_op =
  (* Binary operations between numbers and booleans *)
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | And [@printer fun fmt () -> fprintf fmt "∧"]
  | Or [@printer fun fmt () -> fprintf fmt "∨"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
  (* Comparison operators on expressions *)
  | Equal [@printer fun fmt () -> fprintf fmt "="]
  | NotEqual [@printer fun fmt () -> fprintf fmt "≠"]
  | LessOrEqual [@printer fun fmt () -> fprintf fmt "≤"]
  | LessThan [@printer fun fmt () -> fprintf fmt "<"]
  | GreaterOrEqual [@printer fun fmt () -> fprintf fmt "≥"]
  | GreaterThan [@printer fun fmt () -> fprintf fmt ">"]
  (* Constructor for pairs *)
  | Comma [@printer fun fmt () -> fprintf fmt ","]
[@@deriving eq, show { with_path = false }]

(* Expressions *)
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
[@@deriving eq]

and 'd typed_expr = {
  expr : 'd expr;
  tau : basic_var_type; [@equal is_same_type]
}
[@@deriving eq]

(* The printers are written by hand rather than derived: this version of
   ppx_deriving.show hoists [@printer] bodies out of the generated
   [fun poly_d ...] binder, so a custom printer cannot reach the parameter's
   printer. The output is byte-for-byte what the derived version produced when
   [expr] was monomorphic -- in particular [pp_typed_expr] reproduces
   ppx_deriving's record layout, which expect-test output depends on. *)
let rec pp_expr :
    'd.
    (Stdlib.Format.formatter -> 'd -> unit) ->
    Stdlib.Format.formatter ->
    'd expr ->
    unit =
 fun poly_d fmt x ->
  let fprintf = Stdlib.Format.fprintf in
  let show_d mu = Stdlib.Format.asprintf "%a" poly_d mu in
  let show_expr e = Stdlib.Format.asprintf "%a" (pp_expr poly_d) e in
  match x with
  | Id id -> fprintf fmt "%s" id.id
  | ValI n -> fprintf fmt "%d" n
  | ValB b -> fprintf fmt "%b" b
  | ValR v -> fprintf fmt "%.2f" v
  | Unop (op, a1) ->
      fprintf fmt "%s(%s)" (show_expr_un_op op) (show_expr a1.expr)
  | Binop (op, a1, a2) ->
      fprintf fmt "%s %s %s" (show_expr a1.expr) (show_expr_bin_op op)
        (show_expr a2.expr)
  | TernaryOp (ag, a1, a2) ->
      fprintf fmt "%s ? %s : %s" (show_expr ag.expr) (show_expr a1.expr)
        (show_expr a2.expr)
  | DistributionEq (mu1, mu2) -> fprintf fmt "%s = %s" (show_d mu1) (show_d mu2)
  | ProbOf (mu, v) -> fprintf fmt "%s(%s)" (show_d mu) (show_value v)

and pp_typed_expr :
    'd.
    (Stdlib.Format.formatter -> 'd -> unit) ->
    Stdlib.Format.formatter ->
    'd typed_expr ->
    unit =
 fun poly_d fmt x ->
  let fprintf = Stdlib.Format.fprintf in
  fprintf fmt "@[<2>{ ";
  fprintf fmt "@[%s =@ " "expr";
  pp_expr poly_d fmt x.expr;
  fprintf fmt "@]";
  fprintf fmt ";@ ";
  fprintf fmt "@[%s =@ " "tau";
  pp_basic_var_type fmt x.tau;
  fprintf fmt "@]";
  fprintf fmt "@ }@]"

let show_expr (poly_d : Stdlib.Format.formatter -> 'd -> unit) (x : 'd expr) :
    string =
  Stdlib.Format.asprintf "%a" (pp_expr poly_d) x

let show_typed_expr (poly_d : Stdlib.Format.formatter -> 'd -> unit)
    (x : 'd typed_expr) : string =
  Stdlib.Format.asprintf "%a" (pp_typed_expr poly_d) x

(** The empty type, used to instantiate {!expr} at "no distribution at all". *)
type nothing = | [@@deriving eq, show { with_path = false }]

type pure_expr = nothing typed_expr [@@deriving eq, show { with_path = false }]
(** An expression that provably contains no distribution. *)
