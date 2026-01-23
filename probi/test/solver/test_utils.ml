(** Values used to define tests *)

open! Base
open Ast.Types
open Ast.Syntax

let syntax_vars : variables_types =
  [
    ("k", { var_type = Basic Boolean; qualifier = VarProgram });
    ("m", { var_type = Basic Boolean; qualifier = VarProgram });
    ("c", { var_type = Basic Boolean; qualifier = VarProgram });
    ("p", { var_type = Basic Real; qualifier = VarUniversal });
  ]

let vars = Ir_of_ast.Types.convert_variables_types syntax_vars
let solver_of_syntax = Ir_of_ast.Assertions.convert_assertion_exn vars []
