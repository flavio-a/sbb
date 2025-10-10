open Parsing.Ast
open Parsing.File_parsing
open Monadlib

(** Check that a boolean expression is correctly defined given some variable
    typings. *)
let rec typecheck (var_types : variables_types) (b : bexpr) :
    (unit, string) result =
  let check_equal =
   fun op a1 a2 ->
    Aexp.check_subexpr_types var_types [ Integer; Real; Boolean ] op a1 a2
    >> Ok ()
  in
  let check_comparison =
   fun a1 a2 ->
    Aexp.check_subexpr_types var_types [ Integer; Real ] "compare" a1 a2
    >> Ok ()
  in
  match b with
  | Equal (a1, a2) -> check_equal "equate" a1 a2
  | NotEqual (a1, a2) -> check_equal "disequate" a1 a2
  | LessOrEqual (a1, a2) -> check_comparison a1 a2
  | LessThan (a1, a2) -> check_comparison a1 a2
  | GreaterOrEqual (a1, a2) -> check_comparison a1 a2
  | GreaterThan (a1, a2) -> check_comparison a1 a2
  | BAnd (b1, b2) -> typecheck var_types b1 >> typecheck var_types b2
  | BOr (b1, b2) -> typecheck var_types b1 >> typecheck var_types b2
