(* This file contains some static checks applied to the parser *)

open Syntax
open Types
open Base

let is_program_variable (context : Types.variables_types) (id : identifier) :
    bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> false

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
