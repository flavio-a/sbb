(* Description and utilities of SMT-solver states. *)

open Encode_expr
open Ir.Types
open Ir.Expr
open Base

let get_variable_sort (ctx : Z3.context) (v_type : var_type) :
    Z3.Sort.sort option =
  match v_type with
  | TDistribution _ -> None
  | TBasic TBoolean -> Some (Z3.Boolean.mk_sort ctx)
  | TBasic TInteger -> Some (Z3.Arithmetic.Integer.mk_sort ctx)
  | TBasic (TIntegerBounded _) -> Some (Z3.Arithmetic.Integer.mk_sort ctx)
  | TBasic (TPair _) -> failwith "Not implemented"
  | TBasic TReal -> Some (Z3.Arithmetic.Real.mk_sort ctx)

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

(** Returns a list of accessors (Z3 expr) to varaibles. Return an association
    identifier -> Z3 expression and a list of the expressions that make up the
    program state. [prefix] is added to program variables. *)
let make_vars_accessors ~(prefix : string) (ctx : Z3.context)
    (vars : variables_types) : accessors_association * Z3.Expr.expr list =
  let vars_with_sort =
    List.map vars ~f:(fun (v, t) ->
        let is_program_var = equal_var_qualifier t.qualifier VarProgram in
        let var_sort = get_variable_sort ctx t.var_type |> Option.value_exn in
        let var_name = if is_program_var then prefix ^ v else v in
        let var_expr = Z3.Expr.mk_const_s ctx var_name var_sort in
        (v, (var_sort, var_expr, is_program_var)))
  in
  let association =
    Hashtbl.of_alist_exn ~growth_allowed:false
      ~size:(List.length vars_with_sort)
      (module Base.String)
      vars_with_sort
    |> Hashtbl.map ~f:(fun (_, var_expr, _) -> var_expr)
  in
  ( association,
    List.filter_map vars_with_sort ~f:(fun (_, (_, expr, is_program_var)) ->
        Option.some_if is_program_var expr) )

(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
let update_st_vars_accessors (vars : variables_types)
    (accessors : accessors_association)
    (accessors_st_vars : accessors_association) : accessors_association =
  Hashtbl.mapi accessors ~f:(fun ~key ~data ->
      if
        (* if key is a program variable *)
        equal_var_qualifier
          (List.Assoc.find_exn ~equal:equal_identifier vars key).qualifier
          VarProgram
      (* Use the existential accessor *)
      then Hashtbl.find_exn accessors_st_vars key
        (* Else forward the previous accessor *)
      else data)
