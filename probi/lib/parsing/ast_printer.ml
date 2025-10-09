(* Printing functions for Ast *)
open Ast

(* Basic printing facility, pretty printing found in ast-printer.ml *)
let rec string_of_aexpr (a : aexpr) : string =
  match a with
  | Id id -> id
  | Val n -> string_of_int n
  | Plus (a1, a2) -> string_of_aexpr a1 ^ " + " ^ string_of_aexpr a2
  | Minus (a1, a2) -> string_of_aexpr a1 ^ " - " ^ string_of_aexpr a2
  | Times (a1, a2) -> string_of_aexpr a1 ^ " * " ^ string_of_aexpr a2

let rec string_of_aexpr_indexed (i : int) (a : aexpr) : string =
  match a with
  | Id id ->
      if Ast_utils.is_program_variable id then Format.sprintf "%s<%n>" id i
      else id
  | Val n -> string_of_int n
  | Plus (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " + " ^ string_of_aexpr_indexed i a2
  | Minus (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " - " ^ string_of_aexpr_indexed i a2
  | Times (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " * " ^ string_of_aexpr_indexed i a2

let rec string_of_bexpr (b : bexpr) : string =
  match b with
  | Equal (a1, a2) -> string_of_aexpr a1 ^ " = " ^ string_of_aexpr a2
  | NotEqual (a1, a2) -> string_of_aexpr a1 ^ " ≠ " ^ string_of_aexpr a2
  | LessOrEqual (a1, a2) -> string_of_aexpr a1 ^ " ≤ " ^ string_of_aexpr a2
  | LessThan (a1, a2) -> string_of_aexpr a1 ^ " < " ^ string_of_aexpr a2
  | GreaterOrEqual (a1, a2) -> string_of_aexpr a1 ^ " ≥ " ^ string_of_aexpr a2
  | GreaterThan (a1, a2) -> string_of_aexpr a1 ^ " > " ^ string_of_aexpr a2
  | BAnd (b1, b2) -> string_of_bexpr b1 ^ " ∧ " ^ string_of_bexpr b2
  | BOr (b1, b2) -> string_of_bexpr b1 ^ " ∨ " ^ string_of_bexpr b2

let rec string_of_bexpr_indexed (i : int) (b : bexpr) : string =
  match b with
  | Equal (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " = " ^ string_of_aexpr_indexed i a2
  | NotEqual (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " ≠ " ^ string_of_aexpr_indexed i a2
  | LessOrEqual (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " ≤ " ^ string_of_aexpr_indexed i a2
  | LessThan (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " < " ^ string_of_aexpr_indexed i a2
  | GreaterOrEqual (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " ≥ " ^ string_of_aexpr_indexed i a2
  | GreaterThan (a1, a2) ->
      string_of_aexpr_indexed i a1 ^ " > " ^ string_of_aexpr_indexed i a2
  | BAnd (b1, b2) ->
      string_of_bexpr_indexed i b1 ^ " ∧ " ^ string_of_bexpr_indexed i b2
  | BOr (b1, b2) ->
      string_of_bexpr_indexed i b1 ^ " ∨ " ^ string_of_bexpr_indexed i b2

let string_of_distribution (mu : distribution) : string =
  match mu with
  | BernoulliF p -> "Ber(" ^ string_of_float p ^ ")"
  | BernoulliI x -> Format.sprintf "Ber(%s)" x
  | Uniform n -> Format.sprintf "U(%n)" n
  | Id d -> d

let rec string_of_var_type (t : var_type) : string =
  match t with
  | Boolean -> "Bool"
  | Integer -> "Int"
  | Float -> "Float"
  | Distribution t -> "Distr(" ^ string_of_var_type t ^ ")"

let rec string_of_assertion (p : assertion) : string =
  match p with
  | Id p -> p
  | Pure b -> "[" ^ string_of_bexpr b ^ "]"
  | And (p1, p2) ->
      "(" ^ string_of_assertion p1 ^ " ∧ " ^ string_of_assertion p2 ^ ")"
  | Star (p1, p2) -> string_of_assertion p1 ^ " * " ^ string_of_assertion p2
  | Exist (x, t, p) ->
      Format.sprintf "∃ %s : %s . (%s)" x (string_of_assertion p)
        (string_of_var_type t)
  | Dist (e, i, mu) ->
      Format.sprintf "%s ~ %s"
        (string_of_aexpr_indexed i e)
        (string_of_distribution mu)
  | Sure (b, i) -> Format.sprintf "|%s|" (string_of_bexpr_indexed i b)
  | Conditioning (mu, v, p) ->
      Format.sprintf "C %s -> %s . (%s)"
        (string_of_distribution mu)
        v (string_of_assertion p)
