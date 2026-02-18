open Types
open Base

type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show { with_path = false }, eq, ord, sexp]

let rec get_type (v : value) : basic_var_type =
  match v with
  | BooleanV _ -> TBoolean
  | IntegerV n -> TIntegerBounded (n + 1)
  | RealV _ -> TReal
  | PairV (v1, v2) ->
      let t1 = get_type v1 in
      let t2 = get_type v2 in
      TPair (t1, t2)
