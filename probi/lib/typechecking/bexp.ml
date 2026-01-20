open Assertions.Syntax
open Assertions.Types
open Base.Or_error

(** Check that a boolean expression is correctly defined given some variable
    typings. *)
let typecheck ?(disallowed_qualifiers : var_qualifier list = [])
    (var_types : variables_types) : bexpr -> unit t =
  let check_equal (op : string) a1 a2 =
    Aexp.check_subexpr_types ~disallowed_qualifiers var_types
      [ Integer; Real; Boolean ] op a1 a2
    |> ignore_m
  in
  let check_comparison a1 a2 =
    Aexp.check_subexpr_types ~disallowed_qualifiers var_types [ Integer; Real ]
      "compare" a1 a2
    |> ignore_m
  in
  let rec go (b : bexpr) =
    match b with
    | Comparison (op, a1, a2) -> (
        match op with
        | Equal -> check_equal "equate" a1 a2
        | NotEqual -> check_equal "disequate" a1 a2
        | LessOrEqual -> check_comparison a1 a2
        | LessThan -> check_comparison a1 a2
        | GreaterOrEqual -> check_comparison a1 a2
        | GreaterThan -> check_comparison a1 a2)
    | BAnd (b1, b2) -> combine_errors_unit [ go b1; go b2 ]
    | BOr (b1, b2) -> combine_errors_unit [ go b1; go b2 ]
  in
  go

(** Check that a boolean expression is correctly defined given some variable
    typings. *)
let rec indexed_typecheck (var_types : variables_types) (b : indexed_bexpr) :
    unit Base.Or_error.t =
  let check_equal op (a1, _) (a2, _) =
    Aexp.check_subexpr_types var_types [ Integer; Real; Boolean ] op a1 a2
    |> ignore_m
  in
  let check_comparison (a1, _) (a2, _) =
    Aexp.check_subexpr_types var_types [ Integer; Real ] "compare" a1 a2
    |> ignore_m
  in
  match b with
  | Comparison (op, a1, a2) -> (
      match op with
      | Equal -> check_equal "equate" a1 a2
      | NotEqual -> check_equal "disequate" a1 a2
      | LessOrEqual -> check_comparison a1 a2
      | LessThan -> check_comparison a1 a2
      | GreaterOrEqual -> check_comparison a1 a2
      | GreaterThan -> check_comparison a1 a2)
  | BAnd (b1, b2) ->
      combine_errors_unit
        [ indexed_typecheck var_types b1; indexed_typecheck var_types b2 ]
  | BOr (b1, b2) ->
      combine_errors_unit
        [ indexed_typecheck var_types b1; indexed_typecheck var_types b2 ]
