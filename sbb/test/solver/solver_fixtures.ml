(** Shared setup for the solver tests: the Z3 context, the variable environment
    the syntax-level tests are written against, and the rendering of a unifier.
*)

open! Base
open Ast.Types
open Ast.Syntax
open Solver.Unifiers

let ctx = Z3.mk_context []

let syntax_vars : variables_types =
  [
    ("k", { var_type = Basic Boolean; qualifier = VarProgram });
    ("m", { var_type = Basic Boolean; qualifier = VarProgram });
    ("c", { var_type = Basic Boolean; qualifier = VarProgram });
    ("p", { var_type = Basic Real; qualifier = VarUniversal });
  ]

let vars =
  Ir_of_ast.Types.convert_variables_types syntax_vars |> Or_error.ok_exn |> fst

let solver_of_syntax p =
  Ir_of_ast.Assertions.convert_assertion vars [] p |> Or_error.ok_exn

let string_of_unifier (u : unifier) : string =
  match u with
  | UEDistr (x, mu) ->
      Printf.sprintf "%s := %s" x.id (Ir.Distribution.show_distribution mu)
  | UEBasicV (x, v) ->
      Printf.sprintf "%s := %s" x.id (Ir.Program_states.show_value v)
  | UEBasicI (x, y) -> Printf.sprintf "%s := %s" x.id y.id
