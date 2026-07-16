(* Printing functions for Ast *)

open Types
open Expr
open Distribution
open Base

let string_of_expr (a : typed_expr) : string =
  let rec go (a : typed_expr) =
    match a.expr with
    | Id { id; tau; idx } ->
        if is_program_variable_type tau then
          Printf.sprintf "%s{%n}" id (idx |> get_identifier_idx)
        else id
    (* | Id { id; _ } -> id *)
    | ValI _ | ValB _ | ValR _ -> show_expr a.expr
    | Unop (op, a1) -> Printf.sprintf "%s(%s)" (show_expr_un_op op) (go a1)
    | Binop (op, a1, a2) ->
        Printf.sprintf "(%s %s %s)" (go a1) (show_expr_bin_op op) (go a2)
    | TernaryOp (ag, a1, a2) ->
        Printf.sprintf "%s ? %s : %s" (go ag) (go a1) (go a2)
    | DistributionEq _ | ProbOf _ -> show_expr a.expr
  in
  go a

let rec string_of_assertion (p : Assertions.assertion) : string =
  match p.p with
  | Pure b -> "[" ^ string_of_expr b ^ "]"
  | And ps ->
      "(" ^ String.concat ~sep:" ∧ " (List.map ~f:string_of_assertion ps) ^ ")"
  | Star ps -> String.concat ~sep:" * " (List.map ~f:string_of_assertion ps)
  | Exist (x, t, p) ->
      Printf.sprintf "∃ %s : %s . (%s)" x (show_var_type t)
        (string_of_assertion p)
  | Dist (ei, mu) ->
      Printf.sprintf "%s ~ %s" (string_of_expr ei) (show_distribution mu)
  | Sure b -> Printf.sprintf "|%s|" (string_of_expr b)
  | Conditioning { eta; v; p; exprs = _ } ->
      Printf.sprintf "C %s -> %s . (%s)" (show_distribution eta) v
        (string_of_assertion p)
  | Relational b -> Printf.sprintf "|_ %s _|" (string_of_expr b)
