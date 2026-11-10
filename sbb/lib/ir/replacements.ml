open Types
open Freevars
open Distribution
open Expr
open Assertions
open Base
open Base.Option.Let_syntax

type replacement =
  | RExpr of typed_expr
  | RDistr of distribution [@deriving show { with_path = false }, eq]

type def_equality =
  (annotated_identifier * replacement[@deriving show { with_path = false }, eq])

let fv_repl (r : replacement) : var_set =
  match r with RExpr e_r -> fv_expr e_r | RDistr mu_r -> fv_distribution mu_r

let fv_annotated_repl (r : replacement) : annotated_identifier list =
  match r with
  | RExpr e -> fv_annotated_expr e
  | RDistr mu -> fv_annotated_distribution mu

let apply_repl
    (repl_e : annotated_identifier -> typed_expr -> 'a -> 'a Or_error.t)
    (repl_mu : annotated_identifier -> distribution -> 'a -> 'a Or_error.t)
    (x : annotated_identifier) (r : replacement) (p : 'a) : 'a option =
  (match r with RExpr e_r -> repl_e x e_r p | RDistr mu_r -> repl_mu x mu_r p)
  |> Result.ok

let apply_repl_expr = apply_repl subst_var_expr replace_distr_expr
let apply_repl_assertion = apply_repl subst_var replace_distr

let apply_repl_distribution =
  apply_repl subst_var_distribution replace_distr_distribution

let apply_repl_def_equality (x : annotated_identifier) (subst : replacement)
    ((y, r_y) : def_equality) : def_equality option =
  match r_y with
  | RExpr e_y ->
      let%map e_y' = apply_repl_expr x subst e_y in
      (y, RExpr e_y')
  | RDistr mu_y ->
      let%map mu_y' = apply_repl_distribution x subst mu_y in
      (y, RDistr mu_y')

let is_def_eq (e : typed_expr) : (annotated_identifier * replacement) option =
  List.find_map ~f:Fn.id
    [
      (* A definition equality is either an equality between expressions *)
      (let%bind e1, e2 = is_equality e in
       let%map x = is_id e1 in
       (x, RExpr e2));
      (* or a DistributionEq *)
      (let%bind mu1, mu2 = is_distribution_eq e in
       let%map x = is_distribution_id mu1 in
       (x, RDistr mu2));
    ]

let expr_of_def_equality ((x, r_x) : def_equality) : typed_expr =
  match r_x with
  | RExpr e_x ->
      {
        expr = Binop (Equal, { expr = Id x; tau = e_x.tau }, e_x);
        tau = TBoolean;
      }
  | RDistr mu_x -> { expr = DistributionEq (Id x, mu_x); tau = TBoolean }
