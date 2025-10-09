(* Definitions of data structures used to hold the result of a file parsing *)
open Ast

type variables_types = (identifier * var_type) list
type distribution_definitions = (identifier * distribution) list
type assertion_definitions = (identifier * assertion) list

type parsed_file = {
  variables_types : variables_types;
  distribution_definitions : distribution_definitions;
  assertion_definitions : assertion_definitions;
  p : assertion;
  q : assertion;
}
