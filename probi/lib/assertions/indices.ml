(** List of free variables in an assertion *)

open Syntax
module IdxSet = Set.Make (Int)

type idx_set = IdxSet.t

open IdxSet

let rec indices_indexed_bexpr (b : indexed_bexpr) : idx_set =
  match b with
  | Comparison (_, (_a1, i1), (_a2, i2)) -> of_list [ i1; i2 ]
  | BAnd (b1, b2) -> union (indices_indexed_bexpr b1) (indices_indexed_bexpr b2)
  | BOr (b1, b2) -> union (indices_indexed_bexpr b1) (indices_indexed_bexpr b2)
