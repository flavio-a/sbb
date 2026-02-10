(** List of free variables in an assertion *)

open Expr
module VarSet = Set.Make (String)

type var_set = VarSet.t

open VarSet

let rec fv_aexpr (a : typed_aexpr) : var_set =
  match a.expr with
  | Id x -> singleton x.id
  | ValI _ | ValB _ | ValR _ -> empty
  | Binop (_, a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)
  | TernaryOp (ag, a1, a2) ->
      union (union (fv_aexpr ag) (fv_aexpr a1)) (fv_aexpr a2)

let rec fv_bexpr (b : bexpr) : var_set =
  match b with
  | BTrue -> empty
  | Comparison (_, a1, a2) -> union (fv_aexpr a1) (fv_aexpr a2)
  | BNot b -> fv_bexpr b
  | BAnd (b1, b2) -> union (fv_bexpr b1) (fv_bexpr b2)
  | BOr (b1, b2) -> union (fv_bexpr b1) (fv_bexpr b2)

let fv_indexed_aexpr ((a, _) : indexed_aexpr) : var_set = fv_aexpr a

let rec fv_indexed_bexpr (b : indexed_bexpr) : var_set =
  match b with
  | Comparison (_, (a1, _), (a2, _)) -> union (fv_aexpr a1) (fv_aexpr a2)
  | BAnd (b1, b2) -> union (fv_indexed_bexpr b1) (fv_indexed_bexpr b2)
  | BOr (b1, b2) -> union (fv_indexed_bexpr b1) (fv_indexed_bexpr b2)

let fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty
  | BernoulliI x -> singleton x.id
  | Uniform _ -> empty
  | Id x -> singleton x.id
