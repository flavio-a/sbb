(** List of free variables in an assertion *)

open Types
open Distribution
open Expr
open Assertions
open Base
open Base.Set

type var_set = Set.M(String).t

let rec vars_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty (module String)
  | BernoulliI x -> singleton (module String) x.id
  | Uniform _ -> empty (module String)
  | IndepProd (mu1, mu2) ->
      union (vars_distribution mu1) (vars_distribution mu2)
  | Id x -> singleton (module String) x.id

(** The set of variables in an expression. *)
let rec vars_expr (a : typed_expr) : var_set =
  match a.expr with
  | Id x -> singleton (module String) x.id
  | ValI _ | ValB _ | ValR _ -> empty (module String)
  | Unop (_, a1) -> vars_expr a1
  | Binop (_, a1, a2) -> union (vars_expr a1) (vars_expr a2)
  | TernaryOp (ag, a1, a2) ->
      union (union (vars_expr ag) (vars_expr a1)) (vars_expr a2)
  | MarginalEq (mu, _, mu') ->
      union (vars_distribution mu) (vars_distribution mu')
  | ProbOf (mu, _) -> vars_distribution mu

(** Compute the set of free variables of an assertion *)
let rec fv (p : assertion) : var_set =
  match p.p with
  | Pure b -> vars_expr b
  | And ps | Star ps ->
      List.map ~f:fv ps |> List.fold ~init:(empty (module String)) ~f:union
  | Exist (x, _t, p) -> remove (fv p) x
  | Dist (a, mu) -> union (vars_expr a) (vars_distribution mu)
  | Sure b -> vars_expr b
  | Conditioning { eta; v; p; exprs = _ } ->
      union (vars_distribution eta) (remove (fv p) v)
  | Relational b -> vars_expr b

(** Get a name fresh wrt to the given set of identifiers. *)
let fresh_name ?(prefix : string = "fresh") (varset : var_set) : identifier =
  let rec get_new (n : int) : string =
    let fresh = prefix ^ "#" ^ Int.to_string n in
    if Set.mem varset fresh then get_new (n + 1) else fresh
  in
  get_new 0
