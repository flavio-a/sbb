(* Type checking for arithmetic expressions *)

open Assertions.Syntax
open Assertions.Printer
open Assertions.Types
open Utils.Result_monad

let get_var_type (var_types : variables_types) (x : identifier) :
    (basic_var_type, string) result =
  match List.assoc_opt x var_types with
  | Some { var_type = Basic t; universal = _ } -> Ok t
  | Some t ->
      Error
        ("Variable " ^ x ^ " has type "
        ^ string_of_annotated_var_type t
        ^ " (not a basic type) in arithmetic expression")
  | None -> Error ("Variable " ^ x ^ " is not defined in arithmetic expression")

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let typecheck_operation (op : aexpr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : (basic_var_type, string) result =
  let check_binop (allowed_types : basic_var_type list) (op : string)
      (t1 : basic_var_type) (t2 : basic_var_type) =
    error_assert (t1 == t2)
      (Printf.sprintf "Sub-expressions have different types (%s and %s)"
         (string_of_basic_var_type t1)
         (string_of_basic_var_type t2))
    >>
    if List.mem t1 allowed_types then Ok t1
    else
      Error
        (Printf.sprintf "Trying to %s sub-expressions of type %s" op
           (string_of_basic_var_type t1))
  in
  match op with
  | Plus -> check_binop [ Integer; Real; Boolean ] "sum" t1 t2
  | Minus -> check_binop [ Integer; Real ] "subtract" t1 t2
  | Times -> check_binop [ Integer; Real; Boolean ] "multiply" t1 t2
  | Xor -> check_binop [ Boolean ] "multiply" t1 t2

(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)
let rec typecheck (var_types : variables_types) (a : aexpr) :
    (basic_var_type, string) result =
  match a with
  | Id x -> get_var_type var_types x
  | Val _ -> Ok Integer
  | Binop (op, a1, a2) ->
      let* t1 = typecheck var_types a1 in
      let* t2 = typecheck var_types a2 in
      typecheck_operation op t1 t2

let check_subexpr_types (var_types : variables_types)
    (allowed_types : basic_var_type list) (op : string) (a1 : aexpr)
    (a2 : aexpr) : (basic_var_type, string) result =
  let* t1 = typecheck var_types a1 in
  let* t2 = typecheck var_types a2 in
  error_assert (t1 == t2)
    (Printf.sprintf
       "Sub-expressions (%s : %s) and (%s : %s) have different types"
       (string_of_aexpr a1)
       (string_of_basic_var_type t1)
       (string_of_aexpr a2)
       (string_of_basic_var_type t2))
  >>
  if List.mem t1 allowed_types then Ok t1
  else
    Error
      (Printf.sprintf "Trying to %s sub-expressions of type %s" op
         (string_of_basic_var_type t1))
