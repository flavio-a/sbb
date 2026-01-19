(** Utilities to replace a variable.

    Conventions:
    - "rename" functions replace a variable with another variables
    - "replace" functions replace a variable with a value (possibly failing if
      types mismatch) *)

open Syntax
open Program_states
open Types
open Base
open Base.Or_error.Let_syntax

let rec rename_var_aexpr (oldx : identifier) (newx : identifier) (a : aexpr) :
    aexpr =
  let r = rename_var_aexpr oldx newx in
  match a with
  | Id x -> Id (if equal_identifier x oldx then newx else x)
  | ValI _ | ValB _ | ValR _ -> a
  | Binop (op, a1, a2) -> Binop (op, r a1, r a2)

let rec replace_var_aexpr (vars_types : variables_types) (x : identifier)
    (v : value) (a : aexpr) : aexpr Or_error.t =
  let r = replace_var_aexpr vars_types x v in
  match a with
  | Id y ->
      if equal_identifier x y then
        match List.Assoc.find vars_types y ~equal:equal_identifier with
        | None -> Or_error.error_string "Shouldn't happen if it typechecks"
        | Some { var_type = Distribution _; qualifier = _ } ->
            Or_error.error_string "Can't replace a distribution variable"
        | Some { var_type = Basic tau_y; qualifier = _ } -> (
            match (tau_y, v) with
            | Boolean, BooleanV b -> return (ValB b)
            | Integer, IntegerV n -> return (ValI n)
            | Real, RealV v -> return (ValR v)
            | _ -> Or_error.error_string "Type mismatch in replacement")
      else return a
  | ValI _ | ValB _ | ValR _ -> return a
  | Binop (op, a1, a2) ->
      r a1 >>= fun a1 ->
      r a2 >>= fun a2 -> return (Binop (op, a1, a2))

let rec rename_var_bexpr (oldx : identifier) (newx : identifier) (b : bexpr) :
    bexpr =
  let ra = rename_var_aexpr oldx newx in
  let rb = rename_var_bexpr oldx newx in
  match b with
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)

let rec replace_var_bexpr (vars_types : variables_types) (x : identifier)
    (v : value) (b : bexpr) : bexpr Or_error.t =
  let ra = replace_var_aexpr vars_types x v in
  let rb = replace_var_bexpr vars_types x v in
  match b with
  | Comparison (op, a1, a2) ->
      ra a1 >>= fun a1 ->
      ra a2 >>= fun a2 -> return (Comparison (op, a1, a2) : bexpr)
  | BAnd (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BAnd (b1, b2) : bexpr)
  | BOr (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BOr (b1, b2) : bexpr)

let rename_var_distribution (oldx : identifier) (newx : identifier)
    (mu : distribution) : distribution =
  match mu with
  | BernoulliI x -> BernoulliI (if equal_identifier x oldx then newx else x)
  | Id x -> Id (if equal_identifier x oldx then newx else x)
  | BernoulliF _ | Uniform _ -> mu

let replace_var_distribution (_vars_types : variables_types) (x : identifier)
    (v : value) (mu : distribution) : distribution Or_error.t =
  match mu with
  | BernoulliI y ->
      if equal_identifier x y then
        match v with
        | RealV v -> return (BernoulliF v)
        | _ -> Or_error.error_string "Type mismatch in replacement"
      else return mu
  | Id y ->
      if equal_identifier x y then
        Or_error.error_string "Can't replace a distribution variable"
      else return mu
  | BernoulliF _ | Uniform _ -> return mu

let rename_var_indexed_aexpr (oldx : identifier) (newx : identifier)
    ((a, i) : indexed_aexpr) : indexed_aexpr =
  (rename_var_aexpr oldx newx a, i)

let replace_var_indexed_aexpr (vars_types : variables_types) (x : identifier)
    (v : value) ((a, i) : indexed_aexpr) : indexed_aexpr Or_error.t =
  replace_var_aexpr vars_types x v a >>| fun a -> (a, i)

let rec rename_var_indexed_bexpr (oldx : identifier) (newx : identifier)
    (bi : indexed_bexpr) : indexed_bexpr =
  let ra = rename_var_indexed_aexpr oldx newx in
  let rb = rename_var_indexed_bexpr oldx newx in
  match bi with
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)

let rec replace_var_indexed_bexpr (vars_types : variables_types)
    (x : identifier) (v : value) (bi : indexed_bexpr) : indexed_bexpr Or_error.t
    =
  let ra = replace_var_indexed_aexpr vars_types x v in
  let rb = replace_var_indexed_bexpr vars_types x v in
  match bi with
  | Comparison (op, a1, a2) ->
      ra a1 >>= fun a1 ->
      ra a2 >>= fun a2 -> return (Comparison (op, a1, a2))
  | BAnd (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BAnd (b1, b2))
  | BOr (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BOr (b1, b2))
