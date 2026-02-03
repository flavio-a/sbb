(* Description and utilities of SMT-solver states. *)

open Encode_expr
open Ir.Expr
open Base
open Base.Option.Let_syntax

type accessors_association = Encode_expr.accessors_association
(** State accessors: it's an association from identifiers to Z3 expressions
    describing that value in the current state *)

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
            get_variable_sort ctx var_type >>| fun s -> (v, s)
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

(** Returns a list of accessors (Z3 expr) to varaibles. Return an association
    identifier -> Z3 expression and a list of the expressions that make up the
    program state. *)
let make_vars_accessors ?(prefix : string = "_u_st_") (ctx : Z3.context)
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

let make_plain_accessors ctx vars =
  make_vars_accessors ~prefix:"" ctx vars |> fst

(** Wraps an expression in universal quantification for all universal variables
    in vars *)
let wrap_in_universal_vars (ctx : Z3.context) (vars : variables_types)
    (expr : Z3.Expr.expr) : Z3.Expr.expr =
  let accessors = make_plain_accessors ctx vars in
  let u_vars, u_constrs =
    List.filter_map vars ~f:(fun (v, t) ->
        match t.qualifier with
        | VarUniversal constr ->
            let var_sort =
              get_variable_sort ctx t.var_type |> Option.value_exn
            in
            Some
              ( Z3.Expr.mk_const_s ctx v var_sort,
                encode_bexpr ctx accessors constr )
        | _ -> None)
    |> List.unzip
  in
  let constraints_imply =
    Z3.Boolean.mk_implies ctx (Z3.Boolean.mk_and ctx u_constrs)
  in
  if List.length u_vars = 0 then expr
  else
    Z3.Quantifier.expr_of_quantifier
      (Z3.Quantifier.mk_forall_const ctx u_vars (constraints_imply expr) None []
         [] None None)
