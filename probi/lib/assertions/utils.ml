(* This file contains some static checks applied to the parser *)

open Syntax
open Types
open Base

let is_program_variable (context : Types.variables_types) (id : identifier) :
    bool =
  match List.Assoc.find ~equal:String.equal context id with
  | None -> false
  | Some t -> equal_var_qualifier t.qualifier VarProgram

let get_universal_variables : Types.variables_types -> Types.variables_types =
  List.filter ~f:(fun (_, v) -> equal_var_qualifier v.qualifier VarUniversal)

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
      And (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:and_to_list)
  | Star ps ->
      Star
        (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:star_to_list)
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
  | BernoulliF p -> Boolean (Float.( < ) p 1.0, Float.( > ) p 0.0)
  | BernoulliI _ -> Boolean (true, true)
  | Uniform n -> IntegerB (List.init n ~f:(fun x -> x))
  | Id x ->
      support_of_distribution_type
        (List.Assoc.find_exn ~equal:String.equal context x).var_type
