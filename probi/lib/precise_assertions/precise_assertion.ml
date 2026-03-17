(** Type for precise assertions *)

open Ir.Types
open Ir.Freevars
open Ir.Program_states
open Ir.Expr
open Ir.Distribution
open Base
open Base.Or_error.Let_syntax

type precise_assertion_leaf =
  | PrecisePure of typed_expr
  | PreciseSure of typed_expr
  | PreciseDist of typed_expr * distribution
[@@deriving eq, show { with_path = false }]

type precise_assertion = {
  conds : (distribution * identifier) list;
  ps : precise_assertion_leaf list;
}
[@@deriving eq, show { with_path = false }]
(** Internal representation of precise assertions. conds is a list of
    conditionings, and ps is a list of *-conjunct leaves.

    We observe that we can always reduce precise assertions to a normal form:
    thanks to C-FRAME and C-PRECISE-UNFRAME we can (equivalently) push * inside
    C. Therefore, we have a sequence of conditionings at the top, followed by a
    single *-conjunct of all the leaves.

    Note that conditionings are sorted: they should be resolved from head to
    tail (an inner conditioning can depend on an outer one). *)

(** Set of free variables of a precise assertion leaf *)
let fv_precise_assertion_leaf (p : precise_assertion_leaf) : var_set =
  match p with
  | PrecisePure e | PreciseSure e -> fv_expr e
  | PreciseDist (e, mu) -> union (fv_expr e) (fv_distribution mu)

(** Set of free variables of a precise assertion *)
let fv_precise_assertion ({ conds; ps } : precise_assertion) : var_set =
  (* Takes all the free variables in ps, then goes through conds in reverse,
     removing the condition variable and adding back the variables in mu. *)
  let fv_ps = union_list (List.map ~f:fv_precise_assertion_leaf ps) in
  List.fold_right conds ~init:fv_ps ~f:(fun (mu, v) fv_curr ->
      union (remove fv_curr v) (fv_distribution mu))

(** Set of all variables of a precise assertion *)
let vars_precise_assertion ({ conds; ps } : precise_assertion) : var_set =
  List.map conds ~f:(fun (mu, v) -> add (fv_distribution mu) v)
  |> List.rev_map_append ~f:fv_precise_assertion_leaf ps
  |> union_list

let replace_var_leaf (old_var : annotated_identifier) (v : value)
    (p : precise_assertion_leaf) : precise_assertion_leaf Or_error.t =
  match p with
  | PrecisePure b ->
      let%map b = replace_var_expr old_var v b in
      PrecisePure b
  | PreciseDist (ai, mu) ->
      let%map ai = replace_var_expr old_var v ai in
      PreciseDist (ai, mu)
  | PreciseSure b ->
      let%map b = replace_var_expr old_var v b in
      PreciseSure b

let replace_var_precise (old_var : annotated_identifier) (v : value)
    ({ conds; ps } : precise_assertion) : precise_assertion Or_error.t =
  let%bind conds, continue =
    List.fold_right conds
      ~init:(return ([], true))
      ~f:(fun (eta, v_name) acc ->
        let%bind conds, continue = acc in
        if continue then
          let%bind new_eta = replace_var_distribution old_var v eta in
          let new_conds = (new_eta, v_name) :: conds in
          if equal_identifier v_name old_var.id then return (new_conds, false)
          else return (new_conds, true)
        else return ((eta, v_name) :: conds, continue))
  in
  if continue then
    let%bind ps = List.map ps ~f:(replace_var_leaf old_var v) |> Or_error.all in
    return { ps; conds }
  else return { ps; conds }

let rename_var_leaf (old_x : identifier) (new_x : annotated_identifier)
    (p : precise_assertion_leaf) : precise_assertion_leaf =
  match p with
  | PrecisePure b ->
      let b = rename_var_expr old_x new_x b in
      PrecisePure b
  | PreciseSure b ->
      let b = rename_var_expr old_x new_x b in
      PreciseSure b
  | PreciseDist (ai, mu) ->
      let ai = rename_var_expr old_x new_x ai in
      let mu = rename_var_distribution old_x new_x mu in
      PreciseDist (ai, mu)

let rename_var_precise (old_x : identifier) (new_x : annotated_identifier)
    ({ conds; ps } : precise_assertion) : precise_assertion =
  let conds, continue =
    List.fold_right conds ~init:([], true) ~f:(fun (eta, v_name) acc ->
        let conds, continue = acc in
        if continue then
          let new_eta = rename_var_distribution old_x new_x eta in
          let new_conds = (new_eta, v_name) :: conds in
          if equal_identifier v_name old_x then (new_conds, false)
          else (new_conds, true)
        else ((eta, v_name) :: conds, continue))
  in
  if continue then
    let ps = List.map ps ~f:(rename_var_leaf old_x new_x) in
    { ps; conds }
  else { ps; conds }

(** Goes through all the condition variables and rename thems with a fresh name
    if they appear in vars. *)
let rename_all_conds (vars : var_set) : precise_assertion -> precise_assertion =
  let rec go ({ conds; ps } : precise_assertion) : precise_assertion =
    match conds with
    | [] -> { conds = []; ps }
    | (mu, v) :: conds' ->
        if mem vars v then
          let new_v = fresh_name ~prefix:v vars in
          let annotated_v : annotated_identifier =
            {
              id = new_v;
              idx = None;
              tau =
                {
                  var_type = TBasic (output_type_of_distribution mu);
                  qualifier = VarConditioning;
                };
            }
          in
          let { conds = conds''; ps } =
            rename_var_precise v annotated_v { conds = conds'; ps } |> go
          in
          { conds = (mu, new_v) :: conds''; ps }
        else
          let { conds = conds''; ps } = { conds = conds'; ps } |> go in
          { conds = (mu, v) :: conds''; ps }
  in
  go
