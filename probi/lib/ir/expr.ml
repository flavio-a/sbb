(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Types
open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show]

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

(** Qualifier for variables

    - VarProgram describes program variables
    - VarUniversal describes universally quantified variables. The bexpr
      constrains the universe of the variable
    - VarSelfConstraint is used to reference a variable inside its own universal
      constraint *)
type var_qualifier =
  | VarProgram
  | VarUniversal of typed_expr
  | VarExistential
  | VarConditioning
  | VarSelfConstraint
[@@deriving eq, show { with_path = false }]

and annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

and annotated_identifier = {
  id : identifier;
  idx : int option;
  tau : annotated_var_type;
}
[@@deriving eq, show]

(* Arithmetic expressions *)
and expr =
  | Id of annotated_identifier [@printer fun fmt id -> fprintf fmt "%s" id.id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Unop of expr_un_op * typed_expr
      [@printer
        fun fmt (op, a1) ->
          fprintf fmt "%s(%s)" (show_expr_un_op op) (show_expr a1.expr)]
  | Binop of expr_bin_op * typed_expr * typed_expr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_expr a1.expr) (show_expr_bin_op op)
            (show_expr a2.expr)]
  | TernaryOp of typed_expr * typed_expr * typed_expr
      [@printer
        fun fmt (ag, a1, a2) ->
          fprintf fmt "%s ? %s : %s" (show_expr ag.expr) (show_expr a1.expr)
            (show_expr a2.expr)]
[@@deriving eq, show { with_path = false }]

and typed_expr = { expr : expr; tau : basic_var_type }
[@@deriving eq, show { with_path = false }]

type 'a definitions = (identifier, 'a) List.Assoc.t
type variables_types = annotated_var_type definitions

let is_program_variable_type (tau : annotated_var_type) : bool =
  equal_var_qualifier VarProgram tau.qualifier

let is_program_variable (context : variables_types) (id : identifier) : bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> raise (Failure ("Unknown variable " ^ id))

let get_identifier_idx : int option -> int = Option.value ~default:1

let is_universal_variable (v : annotated_var_type) : bool =
  match v.qualifier with VarUniversal _ -> true | _ -> false

let get_universal_variables : variables_types -> variables_types =
  List.filter ~f:(fun (_, v) -> is_universal_variable v)
