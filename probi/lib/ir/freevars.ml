(** List of free variables in an assertion *)

open Expr
open Distribution
module VarSet = Set.Make (String)

type var_set = VarSet.t

open VarSet

let rec fv_expr (a : typed_expr) : var_set =
  match a.expr with
  | Id x -> singleton x.id
  | ValI _ | ValB _ | ValR _ -> empty
  | Unop (_, a1) -> fv_expr a1
  | Binop (_, a1, a2) -> union (fv_expr a1) (fv_expr a2)
  | TernaryOp (ag, a1, a2) ->
      union (union (fv_expr ag) (fv_expr a1)) (fv_expr a2)

let fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty
  | BernoulliI x -> singleton x.id
  | Uniform _ -> empty
  | Id x -> singleton x.id
