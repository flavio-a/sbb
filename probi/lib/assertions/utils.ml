(* This file contains some static checks applied to the parser *)

open Syntax
open Program_states

let is_program_variable (context : Types.variables_types) (id : identifier) :
    bool =
  match List.assoc_opt id context with
  | None -> false
  | Some t -> t.qualifier = VarProgram

let and_to_list (p : assertion) : assertion list =
  match p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p with Star ps -> ps | _ -> [ p ]

(** Flattens nested * and /\ *)
let rec flatten_and_star (p : assertion) : assertion =
  match p with
  | Id _ -> p
  | Pure _ -> p
  | Dist _ -> p
  | Sure _ -> p
  | Exist (x, t, p') -> Exist (x, t, flatten_and_star p')
  | Conditioning (mu, v, p') -> Conditioning (mu, v, flatten_and_star p')
  | And ps ->
      And (ps |> List.map flatten_and_star |> List.concat_map and_to_list)
  | Star ps ->
      Star (ps |> List.map flatten_and_star |> List.concat_map star_to_list)
  | Relational _ -> p

(** Guesses the support of a distribution given its type *)
let support_of_distribution_type (tau : var_type) : Types.distribution_support =
  match tau with
  | Distribution Boolean -> Boolean (true, true)
  | Distribution Integer -> Integer
  | Distribution Real -> Real
  | _ -> raise (Invalid_argument "Didn't this type check???")

(** The support of a distribution *)
let support_of_distribution (context : Types.variables_types)
    (mu : distribution) : Types.distribution_support =
  match mu with
  | BernoulliF p -> Boolean (p < 1.0, p > 0.0)
  | BernoulliI _ -> Boolean (true, true)
  | Uniform n -> IntegerB (List.init n (fun x -> x))
  | Id x -> support_of_distribution_type (List.assoc x context).var_type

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
