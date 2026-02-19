(* This file contains some static checks applied to the parser *)

open Types
open Expr
open Assertions
open Base

let is_program_variable_type (tau : annotated_var_type) : bool =
  equal_var_qualifier tau.qualifier VarProgram

let is_distribution_type (tau : var_type) : bool =
  match tau with TBasic _ -> false | TDistribution _ -> true

let is_program_variable (context : variables_types) (id : identifier) : bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> raise (Failure ("Unknown variable " ^ id))

let get_identifier_idx : int option -> int = Option.value ~default:1

let is_universal_variable (v : annotated_var_type) : bool =
  match v.qualifier with VarUniversal _ -> true | _ -> false

let get_universal_variables : variables_types -> variables_types =
  List.filter ~f:(fun (_, v) -> is_universal_variable v)

let and_to_list (p : assertion) : assertion list =
  match p.p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p.p with Star ps -> ps | _ -> [ p ]

let assertion_of_assertion_tree (p : assertion_tree) : assertion = { p }
