(* This file contains some static checks applied to the parser *)

open Ast

(* Static distinction between program and logical variables *)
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
