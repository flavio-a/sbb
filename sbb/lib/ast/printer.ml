(* Printing functions for Ast *)
open Syntax
open Base

let rec string_of_expr_indexed (context : Types.variables_types)
    (a : syntax_expr) (i : int) : string =
  match a with
  | Id id ->
      if Utils.is_program_variable context id then Printf.sprintf "%s<%n>" id i
      else id
  | ValI n -> Int.to_string n
  | ValB b -> Bool.to_string b
  | ValR v -> Float.to_string v
  | Unop (op, a) ->
      Printf.sprintf "%s(%s)"
        (show_syntax_expr_un_op op)
        (string_of_expr_indexed context a i)
  | Binop (op, a1, a2) ->
      Printf.sprintf "(%s %s %s)"
        (string_of_expr_indexed context a1 i)
        (show_syntax_expr_bin_op op)
        (string_of_expr_indexed context a2 i)
  | TernaryOp (ag, a1, a2) ->
      Printf.sprintf "%s ? %s : %s"
        (string_of_expr_indexed context ag i)
        (string_of_expr_indexed context a1 i)
        (string_of_expr_indexed context a2 i)
  | MarginalEq _ -> show_syntax_expr a

let string_of_indexed_expr (context : Types.variables_types)
    ((a, i) : indexed_expr) : string =
  string_of_expr_indexed context a i

let rec string_of_indexed_bexpr (context : Types.variables_types)
    (bi : indexed_bexpr) : string =
  match bi with
  | Comparison (op, a1, a2) ->
      Printf.sprintf "%s %s %s"
        (string_of_indexed_expr context a1)
        (show_syntax_expr_bin_op op)
        (string_of_indexed_expr context a2)
  | BAnd (b1, b2) ->
      string_of_indexed_bexpr context b1
      ^ " ∧ "
      ^ string_of_indexed_bexpr context b2
  | BOr (b1, b2) ->
      string_of_indexed_bexpr context b1
      ^ " ∨ "
      ^ string_of_indexed_bexpr context b2

let rec string_of_assertion (context : Types.variables_types) (p : assertion) :
    string =
  match p with
  | Id p -> p
  | Pure b -> "[" ^ show_syntax_expr b ^ "]"
  | And ps ->
      "("
      ^ String.concat ~sep:" ∧ " (List.map ~f:(string_of_assertion context) ps)
      ^ ")"
  | Star ps ->
      String.concat ~sep:" * " (List.map ~f:(string_of_assertion context) ps)
  | Exist (x, t, p) ->
      Printf.sprintf "∃ %s : %s . (%s)" x (show_syntax_type t)
        (string_of_assertion context p)
  | Dist (ei, mu) ->
      Printf.sprintf "%s ~ %s"
        (string_of_indexed_expr context ei)
        (show_distribution mu)
  | Sure (b, i) -> Printf.sprintf "|%s|" (string_of_expr_indexed context b i)
  | Conditioning (mu, v, p) ->
      Printf.sprintf "C %s -> %s . (%s)" (show_distribution mu) v
        (string_of_assertion context p)
  | Relational bi ->
      Printf.sprintf "|_ %s _|" (string_of_indexed_bexpr context bi)
  | Own ei -> Printf.sprintf "own(%s)" (string_of_indexed_expr context ei)
