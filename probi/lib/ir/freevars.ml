(** List of free variables in an assertion *)

open Expr
open Distribution
open Base
open Base.Set

type var_set = Set.M(String).t

let rec fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty (module String)
  | BernoulliI x -> singleton (module String) x.id
  | Uniform _ -> empty (module String)
  | IndepProd (mu1, mu2) -> union (fv_distribution mu1) (fv_distribution mu2)
  | Id x -> singleton (module String) x.id

let rec fv_expr (a : typed_expr) : var_set =
  match a.expr with
  | Id x -> singleton (module String) x.id
  | ValI _ | ValB _ | ValR _ -> empty (module String)
  | Unop (_, a1) -> fv_expr a1
  | Binop (_, a1, a2) -> union (fv_expr a1) (fv_expr a2)
  | TernaryOp (ag, a1, a2) ->
      union (union (fv_expr ag) (fv_expr a1)) (fv_expr a2)
  | MarginalsEq (mu, _, mu') -> union (fv_distribution mu) (fv_distribution mu')
  | ProbOf (mu, _) -> fv_distribution mu
