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

let preprocess_parsed_file (pf : parsed_file) : parsed_file =
  {
    variables_types = pf.variables_types;
    distribution_definitions = pf.distribution_definitions;
    assertion_definitions =
      List.map
        (fun (i, p) -> (i, Ast_utils.flatten_and_star p))
        pf.assertion_definitions;
    p = Ast_utils.flatten_and_star pf.p;
    q = Ast_utils.flatten_and_star pf.q;
  }
