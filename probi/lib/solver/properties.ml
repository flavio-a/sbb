(** Utility functions to compute some simple properties of assertions *)

open Ir.Assertions
module FV = Ir.Freevars
module FVS = Ir.Freevars.VarSet
module IDX = Ir.Indices
module IDXS = Ir.Indices.IdxSet
open Base

(** Check if an assertion is precise (conservative approximation) *)
let rec is_precise (p : assertion) : bool =
  match p.p with
  | Pure _ -> true
  | And _ -> false
  | Star ps -> List.for_all ~f:is_precise ps
  | Exist _ -> false
  | Dist _ -> true
  | Sure _ -> true
  | Conditioning { p; eta; v = _v; exprs } ->
      (not (Ir.Utils.is_distribution_id eta))
      && (not (List.is_empty exprs))
      && is_precise p
  | Relational _ -> false

(** Check if an assertion is persistent (conservative approximation) *)
let rec is_persistent (p : assertion) : bool =
  match p.p with
  | Pure _ -> true
  | And _ -> false (* TODO: check, but probably true *)
  | Star ps -> List.for_all ~f:is_persistent ps
  | Exist (_x, _t, p) -> is_persistent p
  | Dist _ -> false
  | Sure _ -> true
  | Conditioning _ -> false (* TODO check *)
  | Relational _ -> false (* TODO check *)

(** Compute the set of free variables of an assertion *)
let rec fv (p : assertion) : FV.var_set =
  match p.p with
  | Pure b -> FV.fv_bexpr b
  | And ps | Star ps ->
      List.map ~f:fv ps |> List.fold_left ~f:FVS.union ~init:FVS.empty
  | Exist (x, _t, p) -> FVS.remove x (fv p)
  | Dist ((a, _), mu) -> FVS.union (FV.fv_aexpr a) (FV.fv_distribution mu)
  | Sure (b, _i) -> FV.fv_bexpr b
  | Conditioning { eta; v; p; exprs = _ } ->
      FVS.union (FV.fv_distribution eta) (FVS.remove v (fv p))
  | Relational bi -> FV.fv_indexed_bexpr bi

(** Compute the set of indices of an assertion (syntactic approximation) *)
let rec indices (p : assertion) : IDXS.t =
  match p.p with
  | Pure _ -> IDXS.empty
  | And ps | Star ps ->
      List.map ~f:indices ps |> List.fold_left ~f:IDXS.union ~init:IDXS.empty
  | Exist (_x, _t, p) -> indices p
  | Dist ((_, i), _) | Sure (_, i) -> IDXS.singleton i
  | Conditioning { eta = _; _ } -> indices p
  | Relational ib -> IDX.indices_indexed_bexpr ib
