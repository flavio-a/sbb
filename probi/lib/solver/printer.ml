module Syntax = Assertions.Syntax
open Assertions.Printer
open Solver_assertions_t
open Base

let rec string_of_assertion (context : Assertions.Types.variables_types)
    (p : assertion) : string =
  match p.p with
  | Id p -> p
  | Pure b -> "[" ^ Syntax.show_bexpr b ^ "]"
  | And ps ->
      "("
      ^ String.concat ~sep:" ∧ " (List.map ~f:(string_of_assertion context) ps)
      ^ ")"
  | Star ps ->
      String.concat ~sep:" * " (List.map ~f:(string_of_assertion context) ps)
  | Exist (x, t, p) ->
      Printf.sprintf "∃ %s : %s . (%s)" x (Syntax.show_var_type t)
        (string_of_assertion context p)
  | Dist (ei, mu) ->
      Printf.sprintf "%s ~ %s"
        (string_of_indexed_aexpr context ei)
        (Syntax.show_distribution mu)
  | Sure (b, i) -> Printf.sprintf "|%s|" (string_of_bexpr_indexed context b i)
  | Conditioning { eta; v; p; exprs = _ } ->
      Printf.sprintf "C %s -> %s . (%s)"
        (Syntax.show_distribution eta)
        v
        (string_of_assertion context p)
  | Relational bi ->
      Printf.sprintf "|_ %s _|" (string_of_indexed_bexpr context bi)
