(* Printing functions for Ast *)

open Expr
open Assertions
open Base

let string_of_aexpr_indexed (a : typed_aexpr) (i : int) : string =
  let rec go (a : typed_aexpr) =
    match a.expr with
    | Id { id; tau } ->
        if Utils.is_program_variable_type tau then Printf.sprintf "%s<%n>" id i
        else id
    | ValI n -> Int.to_string n
    | ValB b -> Bool.to_string b
    | ValR v -> Float.to_string v
    | Binop (op, a1, a2) ->
        Printf.sprintf "%s %s %s" (go a1) (show_aexpr_bin_op op) (go a2)
    | TernaryOp (ag, a1, a2) ->
        Printf.sprintf "%s ? %s : %s" (go ag) (go a1) (go a2)
  in
  go a

let string_of_bexpr_indexed (b : bexpr) (i : int) : string =
  let rec go (b : bexpr) =
    match b with
    | BTrue -> show_bexpr b
    | Comparison (op, a1, a2) ->
        Printf.sprintf "%s %s %s"
          (string_of_aexpr_indexed a1 i)
          (show_aexpr_comp_op op)
          (string_of_aexpr_indexed a2 i)
    | BNot b -> "¬ " ^ go b
    | BAnd (b1, b2) -> go b1 ^ " ∧ " ^ go b2
    | BOr (b1, b2) -> go b1 ^ " ∨ " ^ go b2
  in
  go b

let string_of_indexed_aexpr ((a, i) : indexed_aexpr) : string =
  string_of_aexpr_indexed a i

let rec string_of_indexed_bexpr (bi : indexed_bexpr) : string =
  match bi with
  | Comparison (op, a1, a2) ->
      Printf.sprintf "%s %s %s"
        (string_of_indexed_aexpr a1)
        (show_aexpr_comp_op op)
        (string_of_indexed_aexpr a2)
  | BAnd (b1, b2) ->
      string_of_indexed_bexpr b1 ^ " ∧ " ^ string_of_indexed_bexpr b2
  | BOr (b1, b2) ->
      string_of_indexed_bexpr b1 ^ " ∨ " ^ string_of_indexed_bexpr b2

let rec string_of_assertion (p : assertion) : string =
  match p.p with
  | Pure b -> "[" ^ show_bexpr b ^ "]"
  | And ps ->
      "(" ^ String.concat ~sep:" ∧ " (List.map ~f:string_of_assertion ps) ^ ")"
  | Star ps -> String.concat ~sep:" * " (List.map ~f:string_of_assertion ps)
  | Exist (x, t, p) ->
      Printf.sprintf "∃ %s : %s . (%s)" x (show_var_type t)
        (string_of_assertion p)
  | Dist (ei, mu) ->
      Printf.sprintf "%s ~ %s"
        (string_of_indexed_aexpr ei)
        (show_distribution mu)
  | Sure (b, i) -> Printf.sprintf "|%s|" (string_of_bexpr_indexed b i)
  | Conditioning { eta; v; p; exprs = _ } ->
      Printf.sprintf "C %s -> %s . (%s)" (show_distribution eta) v
        (string_of_assertion p)
  | Relational bi -> Printf.sprintf "|_ %s _|" (string_of_indexed_bexpr bi)
