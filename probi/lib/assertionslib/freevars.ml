(** List of free variables in an assertion *)

open Parsing.Ast
module VarSet = Set.Make (String)

type var_set = VarSet.t

open VarSet

let rec fv_aexpr (a : aexpr) : var_set =
  match a with
  | Id x -> singleton x
  | Val _ -> empty
  | Plus (a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)
  | Minus (a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)
  | Times (a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)

let rec fv_bexpr (b : bexpr) : var_set =
  match b with
  | Comparison (_, a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)
  | BAnd (b1, b2) -> union (fv_bexpr b1) (fv_bexpr b2)
  | BOr (b1, b2) -> union (fv_bexpr b1) (fv_bexpr b2)

let rec fv_indexed_bexpr (b : indexed_bexpr) : var_set =
  match b with
  | Comparison (_, (a1, _), (a2, _)) -> union (fv_aexpr a1) (fv_aexpr a2)
  | BAnd (b1, b2) -> union (fv_indexed_bexpr b1) (fv_indexed_bexpr b2)
  | BOr (b1, b2) -> union (fv_indexed_bexpr b1) (fv_indexed_bexpr b2)

let fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty
  | BernoulliI x -> singleton x
  | Uniform _ -> empty
  | Id x -> singleton x

let rec fv_assertion (p : assertion) : var_set =
  match p with
  | Id x -> singleton x
  | Pure b -> fv_bexpr b
  | And ps -> List.map fv_assertion ps |> List.fold_left union empty
  | Star ps -> List.map fv_assertion ps |> List.fold_left union empty
  | Exist (x, _t, p) -> remove x (fv_assertion p)
  | Dist ((a, _), mu) -> union (fv_aexpr a) (fv_distribution mu)
  | Sure (b, _i) -> fv_bexpr b
  | Conditioning (mu, x, p) ->
      union (fv_distribution mu) (remove x (fv_assertion p))
  | Relational bi -> fv_indexed_bexpr bi
