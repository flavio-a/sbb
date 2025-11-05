(** Utilities to rename a variable *)

open Syntax

let rec rename_var_aexpr (oldx : identifier) (newx : identifier) (a : aexpr) :
    aexpr =
  let r = rename_var_aexpr oldx newx in
  match a with
  | Id x -> Id (if x = oldx then newx else x)
  | Val _ -> a
  | Binop (op, a1, a2) -> Binop (op, r a1, r a2)

let rec rename_var_bexpr (oldx : identifier) (newx : identifier) (b : bexpr) :
    bexpr =
  let ra = rename_var_aexpr oldx newx in
  let rb = rename_var_bexpr oldx newx in
  match b with
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)

let rename_var_distribution (oldx : identifier) (newx : identifier)
    (mu : distribution) : distribution =
  match mu with
  | BernoulliI x -> BernoulliI (if x = oldx then newx else x)
  | Id x -> Id (if x = oldx then newx else x)
  | BernoulliF _ | Uniform _ -> mu

let rename_var_indexed_aexpr (oldx : identifier) (newx : identifier)
    ((a, i) : indexed_aexpr) : indexed_aexpr =
  (rename_var_aexpr oldx newx a, i)

let rec rename_var_indexed_bexpr (oldx : identifier) (newx : identifier)
    (bi : indexed_bexpr) : indexed_bexpr =
  let ra = rename_var_indexed_aexpr oldx newx in
  let rb = rename_var_indexed_bexpr oldx newx in
  match bi with
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)
