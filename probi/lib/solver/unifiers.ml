open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Base

(** A description of how to unify an existential variable *)
type unifier =
  | UEDistr of annotated_identifier * distribution
  | UEBasicV of annotated_identifier * value
  | UEBasicI of annotated_identifier * annotated_identifier
[@@deriving eq]

let evar_of_unifier (u : unifier) : identifier =
  match u with UEDistr (id, _) | UEBasicV (id, _) | UEBasicI (id, _) -> id.id

let apply_unifier (q : assertion) (unifier : unifier) : assertion =
  match unifier with
  | UEDistr (x, mu) -> replace_distr x mu q |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var x v q |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_variable x.id y q

let apply_unifiers (unifiers : unifier list) (q : assertion) : assertion =
  List.fold unifiers ~init:q ~f:apply_unifier

let apply_unifier_expr (e : typed_expr) (unifier : unifier) : typed_expr =
  match unifier with
  | UEDistr (x, mu) -> replace_distr_expr x mu e |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var_expr x v e |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_var_expr x.id y e

let apply_unifiers_expr (unifiers : unifier list) (e : typed_expr) : typed_expr
    =
  List.fold unifiers ~init:e ~f:apply_unifier_expr

let apply_unifier_distr (eta : distribution) (unifier : unifier) : distribution
    =
  match unifier with
  | UEDistr (x, mu) -> replace_distr_distribution x mu eta |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var_distribution x v eta |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_var_distribution x.id y eta

let apply_unifiers_distr (unifiers : unifier list) (eta : distribution) :
    distribution =
  List.fold unifiers ~init:eta ~f:apply_unifier_distr
