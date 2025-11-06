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

let rec string_of_aexpr_indexed (a : aexpr) (i : int) : string =
  match a with
  | Id id ->
      if Utils.is_program_variable id then Format.sprintf "%s<%n>" id i else id
  | Val n -> string_of_int n
  | Binop (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_aexpr_indexed a1 i)
        (string_of_aexpr_bin_op op)
        (string_of_aexpr_indexed a2 i)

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

let rec string_of_bexpr_indexed (b : bexpr) (i : int) : string =
  match b with
  | Comparison (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_aexpr_indexed a1 i)
        (string_of_aexpr_comp_ops op)
        (string_of_aexpr_indexed a2 i)
  | BAnd (b1, b2) ->
      string_of_bexpr_indexed b1 i ^ " ∧ " ^ string_of_bexpr_indexed b2 i
  | BOr (b1, b2) ->
      string_of_bexpr_indexed b1 i ^ " ∨ " ^ string_of_bexpr_indexed b2 i

let string_of_indexed_aexpr ((a, i) : indexed_aexpr) : string =
  string_of_aexpr_indexed a i

let rec string_of_indexed_bexpr (bi : indexed_bexpr) : string =
  match bi with
  | Comparison (op, a1, a2) ->
      Format.sprintf "%s %s %s"
        (string_of_indexed_aexpr a1)
        (string_of_aexpr_comp_ops op)
        (string_of_indexed_aexpr a2)
  | BAnd (b1, b2) ->
      string_of_indexed_bexpr b1 ^ " ∧ " ^ string_of_indexed_bexpr b2
  | BOr (b1, b2) ->
      string_of_indexed_bexpr b1 ^ " ∨ " ^ string_of_indexed_bexpr b2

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

let rec string_of_assertion (p : assertion) : string =
  match p with
  | Id p -> p
  | Pure b -> "[" ^ string_of_bexpr b ^ "]"
  | And ps -> "(" ^ String.concat " ∧ " (List.map string_of_assertion ps) ^ ")"
  | Star ps -> String.concat " * " (List.map string_of_assertion ps)
  | Exist (x, t, p) ->
      Format.sprintf "∃ %s : %s . (%s)" x (string_of_var_type t)
        (string_of_assertion p)
  | Dist (ei, mu) ->
      Format.sprintf "%s ~ %s"
        (string_of_indexed_aexpr ei)
        (string_of_distribution mu)
  | Sure (b, i) -> Format.sprintf "|%s|" (string_of_bexpr_indexed b i)
  | Conditioning (mu, v, p) ->
      Format.sprintf "C %s -> %s . (%s)"
        (string_of_distribution mu)
        v (string_of_assertion p)
  | Relational bi -> Format.sprintf "|_ %s _|" (string_of_indexed_bexpr bi)
