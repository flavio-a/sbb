(** Utility functions to compute some simple properties of assertions *)

open Ir.Assertions
module FV = Ir.Freevars
module FVS = Ir.Freevars.VarSet
module IDX = Ir.Indices
module IDXS = Ir.Indices.IdxSet
open Base

val is_precise : assertion -> bool
(** Check if an assertion is precise (conservative approximation) *)

val is_persistent : assertion -> bool
(** Check if an assertion is persistent (conservative approximation) *)

val fv : assertion -> FV.var_set
(** Compute the set of free variables of an assertion *)

val indices : assertion -> IDXS.t
(** Compute the set of indices of an assertion (syntactic approximation) *)
