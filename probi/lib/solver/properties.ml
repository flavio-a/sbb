(** Utility functions to compute some simple properties of assertions *)

open Solver_assertions
module FV = Assertions.Freevars
module FVS = Assertions.Freevars.VarSet
module IDX = Assertions.Indices
module IDXS = Assertions.Indices.IdxSet

type context = (identifier * assertion) list

(** Check if an assertion is precise (conservative approximation) *)
let rec is_precise (context : context) (p : assertion) : bool =
  match p.p with
  | Id q -> is_precise context (List.assoc q context)
  | Pure _ -> true
  | And _ -> false (* conservative approximation *)
  | Star ps -> List.for_all (is_precise context) ps
  | Exist _ -> false (* conservative approximation *)
  | Dist _ -> true
  | Sure _ -> true
  | Conditioning (_mu, _x, _p) -> false (* conservative approximation *)
  | Relational _ -> false (* conservative approximation *)

(** Check if an assertion is persistent (conservative approximation) *)
let rec is_persistent (context : context) (p : assertion) : bool =
  match p.p with
  | Id q -> is_persistent context (List.assoc q context)
  | Pure _ -> true
  | And _ -> false (* TODO check *)
  | Star ps -> List.for_all (is_persistent context) ps
  | Exist (_x, _t, p) -> is_persistent context p
  | Dist _ -> false
  | Sure _ -> true
  | Conditioning (_mu, _x, _p) -> false (* conservative approximation *)
  | Relational _ -> false (* conservative approximation *)

(** Compute the set of free variables of an assertion *)
let rec fv (context : context) (p : assertion) : FV.var_set =
  match p.p with
  | Id x -> fv context (List.assoc x context)
  | Pure b -> FV.fv_bexpr b
  | And ps | Star ps ->
      List.map (fv context) ps |> List.fold_left FVS.union FVS.empty
  | Exist (x, _t, p) -> FVS.remove x (fv context p)
  | Dist ((a, _), mu) -> FVS.union (FV.fv_aexpr a) (FV.fv_distribution mu)
  | Sure (b, _i) -> FV.fv_bexpr b
  | Conditioning (mu, x, p) ->
      FVS.union (FV.fv_distribution mu) (FVS.remove x (fv context p))
  | Relational bi -> FV.fv_indexed_bexpr bi

(** Compute the set of indices of an assertion (syntactic approximation) *)
let rec indices (context : context) (p : assertion) : IDXS.t =
  match p.p with
  | Id q -> indices context (List.assoc q context)
  | Pure _ -> IDXS.empty
  | And ps | Star ps ->
      List.map (indices context) ps |> List.fold_left IDXS.union IDXS.empty
  | Exist (_x, _t, p) -> indices context p
  | Dist ((_, i), _) | Sure (_, i) -> IDXS.singleton i
  | Conditioning (_mu, _x, p) -> indices context p
  | Relational ib -> IDX.indices_indexed_bexpr ib
