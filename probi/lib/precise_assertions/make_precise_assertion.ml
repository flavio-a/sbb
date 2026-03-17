(** Functions to transform an assertion in a precise assertion. *)

open Ir.Freevars
open Ir.Distribution
open Ir.Assertions
open Precise_assertion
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
      (* rename bound variables on conds to avoid captures *)
      let fvs = union_list (List.map ~f:vars_precise_assertion pps) in
      let _, pps =
        List.fold_map pps ~init:fvs ~f:(fun fvs pp ->
            let pp' = rename_all_conds fvs pp in
            (union fvs (vars_precise_assertion pp'), pp'))
      in
      {
        ps = List.concat_map pps ~f:(fun pp -> pp.ps);
        conds = List.concat_map pps ~f:(fun pp -> pp.conds);
      }
  | Conditioning { eta; v; p; exprs } ->
      if not (is_finite_support eta) then error_string "Infinite conditioning"
      else if List.is_empty exprs then error_string "Imprecise conditioning"
      else
        let%map pp = precise_assertion_of_assertion p in
        { conds = (eta, v) :: pp.conds; ps = pp.ps }
  | And _ -> error_string "And is not precise"
  | Exist _ -> error_string "Exist is not precise"
  | Relational _ -> error_string "Relational not supported"

let assertion_of_precise_leaf (p : precise_assertion_leaf) : assertion =
  match p with
  | PrecisePure e -> Pure e |> aoat
  | PreciseSure e -> Sure e |> aoat
  | PreciseDist (e, mu) -> Dist (e, mu) |> aoat

let assertion_of_precise_assertion ({ conds; ps } : precise_assertion) :
    assertion =
  let ps = Star (List.map ps ~f:assertion_of_precise_leaf) |> aoat in
  if List.is_empty conds then ps
  else failwith "Precise conditioning back to assertion not implemented"
