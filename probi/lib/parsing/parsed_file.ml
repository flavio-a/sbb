(* Definitions of data structures used to hold the result of a file parsing *)
open Assertions.Syntax
open Assertions.Types

type parsed_file = {
  variables_types : variables_types;
  assertion_definitions : assertion_definitions;
  p : assertion;
  q : assertion;
}
