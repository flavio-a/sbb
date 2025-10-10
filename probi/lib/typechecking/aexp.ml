(* Type checking for arithmetic expressions *)

open Parsing.Ast
open Parsing.File_parsing
open Parsing.Ast_printer

open Monadlib

(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)
let rec typecheck (var_types : variables_types) (a : aexpr) :
    (var_type, string) result =
  let check_binop = check_subexpr_types var_types [ Integer; Real; Boolean ] in
  match a with
  | Id x -> (
      match List.assoc_opt x var_types with
      | Some t -> Ok t
      | None ->
          Error ("Variable " ^ x ^ " is not defined in arithmetic expression"))
  | Val _ -> Ok Integer
  | Plus (a1, a2) -> check_binop "sum" a1 a2
  | Minus (a1, a2) -> check_binop "subtract" a1 a2
  | Times (a1, a2) -> check_binop "multiply" a1 a2

and check_subexpr_types (var_types : variables_types)
    (allowed_types : var_type list) (op : string) (a1 : aexpr) (a2 : aexpr) :
    (var_type, string) result =
  let* t1 = typecheck var_types a1 in
  let* t2 = typecheck var_types a2 in
  error_assert (t1 == t2)
    (Printf.sprintf
       "Sub-expressions (%s : %s) and (%s : %s) have different types"
       (string_of_aexpr a1) (string_of_var_type t1) (string_of_aexpr a2)
       (string_of_var_type t2))
  >>
  if List.mem t1 allowed_types then Ok t1
  else
    Error
      (Printf.sprintf "Trying to %s sub-expressions of type %s" op
         (string_of_var_type t1))
