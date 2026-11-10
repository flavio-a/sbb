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
