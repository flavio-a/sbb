(** Functions to transform an assertion in a precise assertion. *)

open Prob_space_t
open Ir
open Ir.Expr
open Base
open Base.Or_error

let rec precise_assertion_of_assertion (p : Ir.Assertions.assertion) :
    precise_assertion Or_error.t =
  match p.p with
  | Assertions.Pure b -> { ps = [ PrecisePure b ]; conds = [] } |> return
  | Assertions.Dist (ai, mu) ->
      { ps = [ PreciseDist (ai, mu) ]; conds = [] } |> return
  | Assertions.Sure (b, i) ->
      { ps = [ PreciseSure (b, i) ]; conds = [] } |> return
  | Assertions.Star ps ->
      ps |> List.map ~f:precise_assertion_of_assertion |> Or_error.all
      >>| fun pps ->
      {
        ps = List.concat_map pps ~f:(fun pp -> pp.ps);
        conds = List.concat_map pps ~f:(fun pp -> pp.conds);
      }
  | Assertions.Conditioning { eta; v; p; exprs } ->
      if Ir.Utils.is_distribution_id eta || List.is_empty exprs then
        error_string "Imprecise conditioning"
      else
        precise_assertion_of_assertion p >>| fun pp ->
        { conds = (eta, v) :: pp.conds; ps = pp.ps }
  | Assertions.Id _ -> error_string "Formulae identifiers unsupported"
  | Assertions.And _ -> error_string "And is not precise"
  | Assertions.Exist _ -> error_string "Exist is not precise"
  | Assertions.Relational _ -> error_string "Relational not supported"

let replace_variable_leaf (old_var : annotated_identifier)
    (v : Ir.Program_states.value) (p : precise_assertion_leaf) :
    precise_assertion_leaf Or_error.t =
  match p with
  | PrecisePure b ->
      Ir.Rename.replace_var_bexpr old_var v b >>| fun b -> PrecisePure b
  | PreciseDist (ai, mu) ->
      Ir.Rename.replace_var_indexed_aexpr old_var v ai >>| fun ai ->
      PreciseDist (ai, mu)
  | PreciseSure (b, i) ->
      Ir.Rename.replace_var_bexpr old_var v b >>| fun b -> PreciseSure (b, i)

let replace_variable ({ conds; ps } : precise_assertion)
    (old_var : annotated_identifier) (v : Ir.Program_states.value) :
    precise_assertion Or_error.t =
  List.fold_right conds
    ~init:(return ([], true))
    ~f:(fun (eta, v_name) acc ->
      acc >>= fun (conds, continue) ->
      if continue then
        Ir.Rename.replace_var_distribution old_var v eta >>| fun new_eta ->
        let new_conds = (new_eta, v_name) :: conds in
        if equal_identifier v_name old_var.id then (new_conds, false)
        else (new_conds, true)
      else return ((eta, v_name) :: conds, continue))
  >>= fun (conds, continue) ->
  if continue then
    List.map ps ~f:(replace_variable_leaf old_var v) |> Or_error.all
    >>= fun ps -> return { ps; conds }
  else return { ps; conds }
