(** Functions to transform an assertion in a precise assertion. *)

open Prob_space_t
open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Base
open Base.Or_error
open Base.Or_error.Let_syntax

let rec precise_assertion_of_assertion (p : assertion) :
    precise_assertion Or_error.t =
  match p.p with
  | Pure b -> { ps = [ PrecisePure b ]; conds = [] } |> return
  | Dist (ai, mu) ->
      if is_finite_support mu then
        { ps = [ PreciseDist (ai, mu) ]; conds = [] } |> return
      else
        errorf "Distribution %s doesn't have (known) finite support"
          (show_distribution mu)
  | Sure b -> { ps = [ PreciseSure b ]; conds = [] } |> return
  | Star ps ->
      let%map pps =
        ps |> List.map ~f:precise_assertion_of_assertion |> Or_error.all
      in
      (* TODO rename bound variables on conds to avoid captures *)
      {
        ps = List.concat_map pps ~f:(fun pp -> pp.ps);
        conds = List.concat_map pps ~f:(fun pp -> pp.conds);
      }
  | Conditioning { eta; v; p; exprs } ->
      if (not (is_finite_support eta)) || List.is_empty exprs then
        error_string "Imprecise conditioning"
      else
        let%map pp = precise_assertion_of_assertion p in
        { conds = (eta, v) :: pp.conds; ps = pp.ps }
  | And _ -> error_string "And is not precise"
  | Exist _ -> error_string "Exist is not precise"
  | Relational _ -> error_string "Relational not supported"

let replace_variable_leaf (old_var : annotated_identifier)
    (v : Ir.Program_states.value) (p : precise_assertion_leaf) :
    precise_assertion_leaf Or_error.t =
  match p with
  | PrecisePure b ->
      let%map b = Ir.Rename.replace_var_expr old_var v b in
      PrecisePure b
  | PreciseDist (ai, mu) ->
      let%map ai = Ir.Rename.replace_var_expr old_var v ai in
      PreciseDist (ai, mu)
  | PreciseSure b ->
      let%map b = Ir.Rename.replace_var_expr old_var v b in
      PreciseSure b

let replace_variable ({ conds; ps } : precise_assertion)
    (old_var : annotated_identifier) (v : Ir.Program_states.value) :
    precise_assertion Or_error.t =
  let%bind conds, continue =
    List.fold_right conds
      ~init:(return ([], true))
      ~f:(fun (eta, v_name) acc ->
        let%bind conds, continue = acc in
        if continue then
          let%bind new_eta = Ir.Rename.replace_var_distribution old_var v eta in
          let new_conds = (new_eta, v_name) :: conds in
          if equal_identifier v_name old_var.id then return (new_conds, false)
          else return (new_conds, true)
        else return ((eta, v_name) :: conds, continue))
  in
  if continue then
    let%map ps =
      List.map ps ~f:(replace_variable_leaf old_var v) |> Or_error.all
    in
    { ps; conds }
  else return { ps; conds }
