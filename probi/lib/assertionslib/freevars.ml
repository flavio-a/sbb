(** List of free variables in an assertion *)

open Parsing.Ast
module VarSet = Set.Make (String)

type var_set = VarSet.t

let rec fv_aexpr (a : aexpr) : var_set =
  match a with
  | Id x -> VarSet.singleton x
  | Val _ -> VarSet.empty
  | Plus (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | Minus (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | Times (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)

let rec fv_bexpr (b : bexpr) : var_set =
  match b with
  | Equal (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | NotEqual (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | LessOrEqual (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | LessThan (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | GreaterOrEqual (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | GreaterThan (a1, a2) -> VarSet.union (fv_aexpr a1) (fv_aexpr a2)
  | BAnd (b1, b2) -> VarSet.union (fv_bexpr b1) (fv_bexpr b2)
  | BOr (b1, b2) -> VarSet.union (fv_bexpr b1) (fv_bexpr b2)

let fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> VarSet.empty
  | BernoulliI x -> VarSet.singleton x
  | Uniform _ -> VarSet.empty
  | Id x -> VarSet.singleton x

let rec fv_assertion (p : assertion) : var_set =
  match p with
  | Id x -> VarSet.singleton x
  | Pure b -> fv_bexpr b
  | And (p, q) -> VarSet.union (fv_assertion p) (fv_assertion q)
  | Star (p, q) -> VarSet.union (fv_assertion p) (fv_assertion q)
  | Exist (x, _t, p) -> VarSet.remove x (fv_assertion p)
  | Dist (a, _i, mu) -> VarSet.union (fv_aexpr a) (fv_distribution mu)
  | Sure (b, _i) -> fv_bexpr b
  | Conditioning (mu, x, p) ->
      VarSet.union (fv_distribution mu) (VarSet.remove x (fv_assertion p))
