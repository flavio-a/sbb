(* Description and utilities of SMT-solver states. *)

open Assertions.Syntax
(* open Assertions.Types *)

type value = BooleanV of bool | IntegerV of int | RealV of float

(* let is_boolean (v : value) : bool =
  match v with BooleanV _ -> true | _ -> false

let is_integer (v : value) : bool =
  match v with IntegerV _ -> true | _ -> false

let is_real (v : value) : bool = match v with RealV _ -> true | _ -> false

type state_t = (string * value) list *)

(* module IntHash = struct
  type t = int

  let equal i j = i = j
  let hash i = i land max_int
end

module IntHashtbl = Hashtbl.Make (IntHash) *)

(* type indexed_state_t = state_t IntHashtbl.t *)

(* let is_compatible_single (vars : variables_types) (st : state_t) : bool =
  List.for_all
    (fun (v, t) ->
      match t with
      | { universal = true; _ } -> true
      | { universal = false; var_type = Distribution _ } -> true
      | { universal = false; var_type = Basic tau } -> (
          match List.assoc_opt v st with
          | None -> false
          | Some v -> (
              match tau with
              | Boolean -> is_boolean v
              | Integer -> is_integer v
              | Real -> is_real v)))
    vars

let is_compatible (vars : variables_types) (st : indexed_state_t) : bool =
  IntHashtbl.to_seq_values st |> Seq.for_all (is_compatible_single vars) *)

(* let rec eval_aexpr (a : aexpr) (st : state_t) : value =
  match a with
  | Id x -> List.assoc x st
  | Val v -> IntegerV v
  | Binop (op, a1, a2) -> (
      let v1 = eval_aexpr a1 st in
      let v2 = eval_aexpr a2 st in
      match op with
      | Plus -> (
          match (v1, v2) with
          | IntegerV n1, IntegerV n2 -> IntegerV (n1 + n2)
          | BooleanV b1, BooleanV b2 -> BooleanV (b1 || b2)
          | RealV f1, RealV f2 -> RealV (f1 +. f2)
          | _ -> raise (Invalid_argument "Invalid type of operands"))
      | Minus -> (
          match (v1, v2) with
          | IntegerV n1, IntegerV n2 -> IntegerV (n1 - n2)
          | RealV f1, RealV f2 -> RealV (f1 -. f2)
          | _ -> raise (Invalid_argument "Invalid type of operands"))
      | Times -> (
          match (v1, v2) with
          | IntegerV n1, IntegerV n2 -> IntegerV (n1 + n2)
          | BooleanV b1, BooleanV b2 -> BooleanV (b1 && b2)
          | RealV f1, RealV f2 -> RealV (f1 *. f2)
          | _ -> raise (Invalid_argument "Invalid type of operands"))
      | Xor -> (
          match (v1, v2) with
          | BooleanV b1, BooleanV b2 -> BooleanV (b1 <> b2)
          | _ -> raise (Invalid_argument "Invalid type of operands")))

let rec eval_bexpr (b : bexpr) (st : state_t) : bool =
  match b with
  | Comparison (op, a1, a2) -> (
      let v1 = eval_aexpr a1 st in
      let v2 = eval_aexpr a2 st in
      match (op, v1, v2) with
      | Equal, _, _ -> v1 = v2
      | NotEqual, _, _ -> v1 <> v2
      | LessOrEqual, IntegerV v1, IntegerV v2 -> v1 <= v2
      | LessOrEqual, RealV v1, RealV v2 -> v1 <= v2
      | LessThan, IntegerV v1, IntegerV v2 -> v1 < v2
      | LessThan, RealV v1, RealV v2 -> v1 < v2
      | GreaterOrEqual, IntegerV v1, IntegerV v2 -> v1 >= v2
      | GreaterOrEqual, RealV v1, RealV v2 -> v1 >= v2
      | GreaterThan, IntegerV v1, IntegerV v2 -> v1 > v2
      | GreaterThan, RealV v1, RealV v2 -> v1 > v2
      | _ -> raise (Invalid_argument "Wrong types in eval_bexpr"))
  | BAnd (b1, b2) ->
      let b1 = eval_bexpr b1 st in
      let b2 = eval_bexpr b2 st in
      b1 && b2
  | BOr (b1, b2) ->
      let b1 = eval_bexpr b1 st in
      let b2 = eval_bexpr b2 st in
      b1 || b2 *)

(** Computes the probability of a given outcome for a given distribution *)
let probability_of_outcome (mu : distribution) (v : value) : float =
  match (mu, v) with
  | BernoulliF p, BooleanV b -> if b then p else 1.0 -. p
  | BernoulliI _, BooleanV _b ->
      raise (Failure "Probabilities of BernoulliI not implemented")
  | Uniform n, IntegerV v ->
      if 0 <= v && v < n then 1. /. Float.of_int n else 0.0
  | _ ->
      raise (Failure "Probabilities of unspecified distributions not implemented")
