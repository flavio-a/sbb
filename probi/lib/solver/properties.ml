(** Utility functions to compute some simple properties of assertions *)

open Ir.Assertions
module FV = Ir.Freevars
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
      (not (Ir.Distribution.is_distribution_id eta))
      && (not (List.is_empty exprs))
      && is_precise p
  | Relational _ -> false

(** Check if an assertion is persistent (conservative approximation) *)
let rec is_persistent (p : assertion) : bool =
  match p.p with
  | Pure _ -> true
  | Sure _ -> true
  | Dist _ -> false
  | Relational _ -> false (* TODO check *)
  | And ps -> List.for_all ~f:is_persistent ps
  | Star ps -> List.for_all ~f:is_persistent ps
  | Exist (_x, _t, p) -> is_persistent p
  | Conditioning _ -> false

(** Compute the set of indices of an assertion (syntactic approximation) *)
let rec indices (p : assertion) : IDXS.t =
  match p.p with
  | Pure _ -> IDXS.empty
  | And ps | Star ps ->
      List.map ~f:indices ps |> List.fold_left ~f:IDXS.union ~init:IDXS.empty
  | Exist (_x, _t, p) -> indices p
  | Dist (a, _) | Sure a -> IDX.indices_typed_expr a
  | Conditioning { eta = _; _ } -> indices p
  | Relational b -> IDX.indices_typed_expr b
