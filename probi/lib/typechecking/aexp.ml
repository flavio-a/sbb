(* Type checking for arithmetic expressions *)

open Assertions.Syntax
open Assertions.Types
open Base
open Base.Or_error

let get_var_type (var_types : variables_types) (x : identifier) :
    basic_var_type Or_error.t =
  match List.Assoc.find ~equal:Base.String.equal var_types x with
  | Some { var_type = Basic t; qualifier = _ } -> Ok t
  | Some t ->
      error_string
        ("Variable " ^ x ^ " has type "
        ^ show_annotated_var_type t
        ^ " (not a basic type) in arithmetic expression")
  | None ->
      error_string ("Variable " ^ x ^ " is not defined in arithmetic expression")

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let typecheck_operation (op : aexpr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : basic_var_type Or_error.t =
  let check_binop (allowed_types : basic_var_type list) (op : string)
      (t1 : basic_var_type) (t2 : basic_var_type) =
    if not (equal_basic_var_type t1 t2) then
      error_string
        (Printf.sprintf "Sub-expressions have different types (%s and %s)"
           (show_basic_var_type t1)
           (show_basic_var_type t2))
    else if List.mem ~equal:equal_basic_var_type allowed_types t1 then Ok t1
    else
      error_string
        (Printf.sprintf "Trying to %s sub-expressions of type %s" op
           (show_basic_var_type t1))
  in
  match op with
  | Plus -> check_binop [ Integer; Real; Boolean ] "sum" t1 t2
  | Minus -> check_binop [ Integer; Real ] "subtract" t1 t2
  | Times -> check_binop [ Integer; Real; Boolean ] "multiply" t1 t2
  | Xor -> check_binop [ Boolean ] "xor" t1 t2
  | Mod -> check_binop [ Integer ] "modulus" t1 t2

(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)
let rec typecheck (var_types : variables_types) (a : aexpr) :
    basic_var_type Or_error.t =
  match a with
  | Id x -> get_var_type var_types x
  | ValI _ -> Ok Integer
  | ValB _ -> Ok Boolean
  | ValR _ -> Ok Real
  | Binop (op, a1, a2) ->
      typecheck var_types a1 >>= fun t1 ->
      typecheck var_types a2 >>= fun t2 -> typecheck_operation op t1 t2

let check_subexpr_types (var_types : variables_types)
    (allowed_types : basic_var_type list) (op : string) (a1 : aexpr)
    (a2 : aexpr) : basic_var_type Or_error.t =
  typecheck var_types a1 >>= fun t1 ->
  typecheck var_types a2 >>= fun t2 ->
  if not (equal_basic_var_type t1 t2) then
    error_string
      (Printf.sprintf
         "Sub-expressions (%s : %s) and (%s : %s) have different types"
         (show_aexpr a1)
         (show_basic_var_type t1)
         (show_aexpr a2)
         (show_basic_var_type t2))
  else if List.mem ~equal:equal_basic_var_type allowed_types t1 then Ok t1
  else
    error_string
      (Printf.sprintf "Trying to %s sub-expressions of type %s" op
         (show_basic_var_type t1))
