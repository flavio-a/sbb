(* Printing functions for Ast *)
open Syntax
open Base

let rec string_of_aexpr_indexed (context : Types.variables_types) (a : aexpr)
    (i : int) : string =
  match a with
  | Id id ->
      if Utils.is_program_variable context id then Printf.sprintf "%s<%n>" id i
      else id
  | ValI n -> Int.to_string n
  | ValB b -> Bool.to_string b
  | ValR v -> Float.to_string v
  | Unop (op, a) ->
      Printf.sprintf "%s(%s)" (show_aexpr_un_op op)
        (string_of_aexpr_indexed context a i)
  | Binop (op, a1, a2) ->
      Printf.sprintf "(%s %s %s)"
        (string_of_aexpr_indexed context a1 i)
        (show_aexpr_bin_op op)
        (string_of_aexpr_indexed context a2 i)
  | TernaryOp (ag, a1, a2) ->
      Printf.sprintf "%s ? %s : %s"
        (string_of_aexpr_indexed context ag i)
        (string_of_aexpr_indexed context a1 i)
        (string_of_aexpr_indexed context a2 i)

let rec string_of_bexpr_indexed (context : Types.variables_types) (b : bexpr)
    (i : int) : string =
  match b with
  | BTrue -> show_bexpr b
  | Comparison (op, a1, a2) ->
      Printf.sprintf "%s %s %s"
        (string_of_aexpr_indexed context a1 i)
        (show_aexpr_comp_op op)
        (string_of_aexpr_indexed context a2 i)
  | BAnd (b1, b2) ->
      string_of_bexpr_indexed context b1 i
      ^ " ∧ "
      ^ string_of_bexpr_indexed context b2 i
  | BOr (b1, b2) ->
      string_of_bexpr_indexed context b1 i
      ^ " ∨ "
      ^ string_of_bexpr_indexed context b2 i
  | BMarginalsEq _ -> show_bexpr b

let string_of_indexed_aexpr (context : Types.variables_types)
    ((a, i) : indexed_aexpr) : string =
  string_of_aexpr_indexed context a i

let rec string_of_indexed_bexpr (context : Types.variables_types)
    (bi : indexed_bexpr) : string =
  match bi with
  | Comparison (op, a1, a2) ->
      Printf.sprintf "%s %s %s"
        (string_of_indexed_aexpr context a1)
        (show_aexpr_comp_op op)
        (string_of_indexed_aexpr context a2)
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
  | Pure b -> "[" ^ show_bexpr b ^ "]"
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
        (string_of_indexed_aexpr context ei)
        (show_distribution mu)
  | Sure (b, i) -> Printf.sprintf "|%s|" (string_of_bexpr_indexed context b i)
  | Conditioning (mu, v, p) ->
      Printf.sprintf "C %s -> %s . (%s)" (show_distribution mu) v
        (string_of_assertion context p)
  | Relational bi ->
      Printf.sprintf "|_ %s _|" (string_of_indexed_bexpr context bi)
  | Own ei -> Printf.sprintf "own(%s)" (string_of_indexed_aexpr context ei)
