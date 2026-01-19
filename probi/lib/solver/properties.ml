(** Utility functions to compute some simple properties of assertions *)

open Solver_assertions_t
module FV = Assertions.Freevars
module FVS = Assertions.Freevars.VarSet
module IDX = Assertions.Indices
module IDXS = Assertions.Indices.IdxSet
open Base

type context = (identifier, assertion) List.Assoc.t

let find_exn = List.Assoc.find_exn ~equal:equal_identifier

(** Check if an assertion is precise (conservative approximation) *)
let rec is_precise (context : context) (p : assertion) : bool =
  match p.p with
  | Id q -> is_precise context (find_exn context q)
  | Pure _ -> true
  | And _ -> false
  | Star ps -> List.for_all ~f:(is_precise context) ps
  | Exist _ -> false
  | Dist _ -> true
  | Sure _ -> true
  | Conditioning { p; eta; v = _v; exprs } ->
      (not (Assertions.Utils.is_distribution_id eta))
      && (not (List.is_empty exprs))
      && is_precise context p
  | Relational _ -> false

(** Check if an assertion is persistent (conservative approximation) *)
let rec is_persistent (context : context) (p : assertion) : bool =
  match p.p with
  | Id q -> is_persistent context (find_exn context q)
  | Pure _ -> true
  | And _ -> false (* TODO: check, but probably true *)
  | Star ps -> List.for_all ~f:(is_persistent context) ps
  | Exist (_x, _t, p) -> is_persistent context p
  | Dist _ -> false
  | Sure _ -> true
  | Conditioning _ -> false (* TODO check *)
  | Relational _ -> false (* TODO check *)

(** Compute the set of free variables of an assertion *)
let rec fv (context : context) (p : assertion) : FV.var_set =
  match p.p with
  | Id x -> fv context (find_exn context x)
  | Pure b -> FV.fv_bexpr b
  | And ps | Star ps ->
      List.map ~f:(fv context) ps |> List.fold_left ~f:FVS.union ~init:FVS.empty
  | Exist (x, _t, p) -> FVS.remove x (fv context p)
  | Dist ((a, _), mu) -> FVS.union (FV.fv_aexpr a) (FV.fv_distribution mu)
  | Sure (b, _i) -> FV.fv_bexpr b
  | Conditioning { eta; v; p; exprs = _ } ->
      FVS.union (FV.fv_distribution eta) (FVS.remove v (fv context p))
  | Relational bi -> FV.fv_indexed_bexpr bi

(** Compute the set of indices of an assertion (syntactic approximation) *)
let rec indices (context : context) (p : assertion) : IDXS.t =
  match p.p with
  | Id q -> indices context (find_exn context q)
  | Pure _ -> IDXS.empty
  | And ps | Star ps ->
      List.map ~f:(indices context) ps
      |> List.fold_left ~f:IDXS.union ~init:IDXS.empty
  | Exist (_x, _t, p) -> indices context p
  | Dist ((_, i), _) | Sure (_, i) -> IDXS.singleton i
  | Conditioning { eta = _; _ } -> indices context p
  | Relational ib -> IDX.indices_indexed_bexpr ib
