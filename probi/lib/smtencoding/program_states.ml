(* Description and utilities of SMT-solver states. *)

open Ir.Types
open Base
open Base.Option.Let_syntax

let get_variable_sort (ctx : Z3.context) (v_type : var_type) :
    Z3.Sort.sort option =
  match v_type with
  | TDistribution _ -> None
  | TBasic TBoolean -> Some (Z3.Boolean.mk_sort ctx)
  | TBasic TInteger -> Some (Z3.Arithmetic.Integer.mk_sort ctx)
  | TBasic TReal -> Some (Z3.Arithmetic.Real.mk_sort ctx)

(** Create the sort of States given variables_types *)
let make_state_sort (ctx : Z3.context) (vars : variables_types) : Z3.Sort.sort =
  let mk_string = Z3.Symbol.mk_string ctx in
  let state_vars =
    List.filter_map
      ~f:(fun (v, t) ->
        match t with
        | { qualifier = VarProgram; var_type } ->
            get_variable_sort ctx var_type >>= fun s -> return (v, s)
        | { qualifier = _; _ } -> None)
      vars
  in
  let state_symb = mk_string "State" in
  Z3.Datatype.mk_sort ctx state_symb
    [
      Z3.Datatype.mk_constructor_s ctx "mkstate" state_symb
        (List.map ~f:(Fn.compose mk_string fst) state_vars)
        (List.map ~f:(fun (_, t) -> Some t) state_vars)
        (List.map ~f:(Fn.const 1) state_vars);
    ]

type accessors_association = (identifier, Z3.Expr.expr) Hashtbl.t
(** State accessors: it's an association from identifiers to Z3 expressions
    describing that value in the current state *)

(** Given a state sort returns an association from variables to accessors *)
let get_accessors (state_sort : Z3.Sort.sort) (st : Z3.Expr.expr) :
    accessors_association =
  Z3.Datatype.get_accessors state_sort
  |> List.hd_exn
  |> Hashtbl.create_with_key_exn
       (module Base.String)
       ~get_key:(Fn.compose Z3.Symbol.get_string Z3.FuncDecl.get_name)
  |> Hashtbl.map ~f:(fun acc -> Z3.FuncDecl.apply acc [ st ])

(** Returns a list of variables that together make the state, and an association
    to access them. *)
let make_split_accessors ?(prefix : string = "_u_st_") (ctx : Z3.context)
    (state_sort : Z3.Sort.sort) : Z3.Expr.expr list * accessors_association =
  let names_with_sorts =
    Z3.Datatype.get_accessors state_sort
    |> List.hd_exn
    |> List.map ~f:(fun f_decl ->
        ( Z3.Symbol.get_string (Z3.FuncDecl.get_name f_decl),
          Z3.FuncDecl.get_range f_decl ))
  in
  ( List.map names_with_sorts ~f:(fun (name, sort) ->
        Z3.Expr.mk_const_s ctx (prefix ^ name) sort),
    Hashtbl.of_alist_exn ~growth_allowed:false
      (module Base.String)
      names_with_sorts
    |> Hashtbl.mapi ~f:(fun ~key ~data ->
        Z3.Expr.mk_const_s ctx (prefix ^ key) data) )
