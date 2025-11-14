(* Printing functions for Ast *)
open Syntax

let string_of_aexpr_bin_op (op : aexpr_bin_op) : string =
  match op with Plus -> "+" | Minus -> "-" | Times -> "*" | Xor -> "⊕"

(* Basic printing facility, pretty printing found in ast-printer.ml *)
let rec string_of_aexpr (a : aexpr) : string =
  match a with
  | Id id -> id
  | Val n -> string_of_int n
  | Binop (op, a1, a2) ->
      Format.sprintf "%s %s %s" (string_of_aexpr a1)
        (string_of_aexpr_bin_op op)
        (string_of_aexpr a2)

let rec string_of_aexpr_indexed (context : Types.variables_types) (a : aexpr)
    (i : int) : string =
  match a with
  | Id id ->
      if Utils.is_program_variable context id then Format.sprintf "%s<%n>" id i
      else id
  | Val n -> string_of_int n
  | Binop (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_aexpr_indexed context a1 i)
        (string_of_aexpr_bin_op op)
        (string_of_aexpr_indexed context a2 i)

let string_of_aexpr_comp_ops (op : aexpr_comp_op) : string =
  match op with
  | Equal -> "="
  | NotEqual -> "≠"
  | LessOrEqual -> "≤"
  | LessThan -> "<"
  | GreaterOrEqual -> "≥"
  | GreaterThan -> ">"

let rec string_of_bexpr (b : bexpr) : string =
  match b with
  | Comparison (op, a1, a2) ->
      Format.sprintf "%s %s %s" (string_of_aexpr a1)
        (string_of_aexpr_comp_ops op)
        (string_of_aexpr a2)
  | BAnd (b1, b2) -> string_of_bexpr b1 ^ " ∧ " ^ string_of_bexpr b2
  | BOr (b1, b2) -> string_of_bexpr b1 ^ " ∨ " ^ string_of_bexpr b2

let rec string_of_bexpr_indexed (context : Types.variables_types) (b : bexpr)
    (i : int) : string =
  match b with
  | Comparison (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_aexpr_indexed context a1 i)
        (string_of_aexpr_comp_ops op)
        (string_of_aexpr_indexed context a2 i)
  | BAnd (b1, b2) ->
      string_of_bexpr_indexed context b1 i
      ^ " ∧ "
      ^ string_of_bexpr_indexed context b2 i
  | BOr (b1, b2) ->
      string_of_bexpr_indexed context b1 i
      ^ " ∨ "
      ^ string_of_bexpr_indexed context b2 i

let string_of_indexed_aexpr (context : Types.variables_types)
    ((a, i) : indexed_aexpr) : string =
  string_of_aexpr_indexed context a i

let rec string_of_indexed_bexpr (context : Types.variables_types)
    (bi : indexed_bexpr) : string =
  match bi with
  | Comparison (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_indexed_aexpr context a1)
        (string_of_aexpr_comp_ops op)
        (string_of_indexed_aexpr context a2)
  | BAnd (b1, b2) ->
      string_of_indexed_bexpr context b1
      ^ " ∧ "
      ^ string_of_indexed_bexpr context b2
  | BOr (b1, b2) ->
      string_of_indexed_bexpr context b1
      ^ " ∨ "
      ^ string_of_indexed_bexpr context b2

let string_of_distribution (mu : distribution) : string =
  match mu with
  | BernoulliF p -> "Ber(" ^ string_of_float p ^ ")"
  | BernoulliI x -> Format.sprintf "Ber(%s)" x
  | Uniform n -> Format.sprintf "U(%n)" n
  | Id d -> d

let string_of_basic_var_type (t : basic_var_type) : string =
  match t with Boolean -> "Bool" | Integer -> "Int" | Real -> "Real"

let string_of_var_type (t : var_type) : string =
  match t with
  | Basic t -> string_of_basic_var_type t
  | Distribution t -> "Distr(" ^ string_of_basic_var_type t ^ ")"

let string_of_annotated_var_type (t : Types.annotated_var_type) : string =
  match t with
  | { var_type = Basic t; _ } -> string_of_basic_var_type t
  | { var_type = Distribution t; _ } -> "Distr(" ^ string_of_basic_var_type t ^ ")"

let rec string_of_assertion (context : Types.variables_types) (p : assertion) :
    string =
  match p with
  | Id p -> p
  | Pure b -> "[" ^ string_of_bexpr b ^ "]"
  | And ps ->
      "("
      ^ String.concat " ∧ " (List.map (string_of_assertion context) ps)
      ^ ")"
  | Star ps -> String.concat " * " (List.map (string_of_assertion context) ps)
  | Exist (x, t, p) ->
      Format.sprintf "∃ %s : %s . (%s)" x (string_of_var_type t)
        (string_of_assertion context p)
  | Dist (ei, mu) ->
      Format.sprintf "%s ~ %s"
        (string_of_indexed_aexpr context ei)
        (string_of_distribution mu)
  | Sure (b, i) -> Format.sprintf "|%s|" (string_of_bexpr_indexed context b i)
  | Conditioning (mu, v, p) ->
      Format.sprintf "C %s -> %s . (%s)"
        (string_of_distribution mu)
        v
        (string_of_assertion context p)
  | Relational bi ->
      Format.sprintf "|_ %s _|" (string_of_indexed_bexpr context bi)
