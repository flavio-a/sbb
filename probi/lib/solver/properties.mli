(** Utility functions to compute some simple properties of assertions *)

open Solver_assertions_t
module FV = Assertions.Freevars
module FVS = Assertions.Freevars.VarSet
module IDX = Assertions.Indices
module IDXS = Assertions.Indices.IdxSet

type context = (identifier, assertion) Base.List.Assoc.t

val is_precise : context -> assertion -> bool
(** Check if an assertion is precise (conservative approximation) *)

val is_persistent : context -> assertion -> bool
(** Check if an assertion is persistent (conservative approximation) *)

val fv : context -> assertion -> FV.var_set
(** Compute the set of free variables of an assertion *)

val indices : context -> assertion -> IDXS.t
(** Compute the set of indices of an assertion (syntactic approximation) *)
