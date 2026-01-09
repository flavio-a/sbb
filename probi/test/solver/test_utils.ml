(** Values used to define tests *)

open! Base
open Assertions.Types
open Assertions.Syntax

let vars : variables_types =
  [
    ("k", { var_type = Basic Boolean; qualifier = VarProgram });
    ("m", { var_type = Basic Boolean; qualifier = VarProgram });
    ("c", { var_type = Basic Boolean; qualifier = VarProgram });
    ("p", { var_type = Basic Real; qualifier = VarUniversal });
  ]
