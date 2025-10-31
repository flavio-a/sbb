(* This file contains some static checks applied to the parser *)

open Syntax

(** Static distinction between program and logical variables *)
let is_program_variable (id : identifier) : bool =
  String.starts_with ~prefix:"x" id
  || String.starts_with ~prefix:"y" id
  || String.starts_with ~prefix:"z" id
  || String.starts_with ~prefix:"w" id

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
  | And ps -> And (List.map flatten_and_star ps |> List.concat_map and_to_list)
  | Star ps ->
      Star (List.map flatten_and_star ps |> List.concat_map star_to_list)
  | Relational _ -> p

type distribution_support = Boolean of (bool * bool) | Integer of int list

(** The support of a distribution *)
let rec support_of_distribution (context : Types.distribution_definitions)
    (mu : distribution) : distribution_support =
  match mu with
  | BernoulliF p -> Boolean (p < 1.0, p > 0.0)
  | BernoulliI _ -> Boolean (true, true)
  | Uniform n -> Integer (List.init n (fun x -> x + 1))
  | Id x -> support_of_distribution context (List.assoc x context)
