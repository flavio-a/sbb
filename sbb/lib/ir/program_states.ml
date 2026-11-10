open Types
open Base
open Base.Option.Let_syntax

type value =
  | BooleanV of bool
  | IntegerV of int
  | RealV of float
  | PairV of value * value
[@@deriving show { with_path = false }, eq, ord, sexp]

let is_booleanv v : bool option =
  match v with BooleanV b -> Some b | _ -> None

let rec get_type (v : value) : basic_var_type =
  match v with
  | BooleanV _ -> TBoolean
  | IntegerV n -> TIntegerBounded (BConst (n + 1))
  | RealV _ -> TReal
  | PairV (v1, v2) ->
      let t1 = get_type v1 in
      let t2 = get_type v2 in
      TPair (t1, t2)

let rec flatten_values (v : value) : value list =
  match v with
  | PairV (v1, v2) -> flatten_values v1 @ flatten_values v2
  | BooleanV _ | IntegerV _ | RealV _ -> [ v ]

let pack_values (tau_out : basic_var_type) (vals : value list) : value option =
  (* Helper: packs what it needs and returns the remaining values *)
  let rec helper (tau_out : basic_var_type) (vals : value list) :
      (value * value list) option =
    match tau_out with
    | TPair (tau1, tau2) ->
        let%bind v1, vals' = helper tau1 vals in
        let%bind v2, vals'' = helper tau2 vals' in
        return (PairV (v1, v2), vals'')
    | TBoolean | TIntegerBounded _ | TInteger | TReal -> (
        match vals with
        | [] -> None
        | v :: vals' ->
            Option.some_if (is_same_type tau_out (get_type v)) (v, vals'))
  in
  helper tau_out vals >>| fst
