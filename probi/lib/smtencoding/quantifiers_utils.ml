(* Description and utilities of SMT-solver states. *)

open Encode_expr
open Program_states
open Ir.Expr
open Z3
open Base

(** Wraps an expression in a universal quantification, taking care of empty list
    of variables. Uses defaults for all the extra parameters. *)
let mk_forall_expr (ctx : context) (u_vars : Expr.expr list) (expr : Expr.expr)
    : Expr.expr =
  if List.length u_vars = 0 then expr
  else
    Quantifier.expr_of_quantifier
      (Quantifier.mk_forall_const ctx u_vars expr None [] [] None None)

(** Wraps an expression in universal quantification for all universal variables
    in vars.

    ASSUMPTION: the accessors used in expr were produced by
    [Program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_universal_vars ?(prefix : string = "_u_st_") (ctx : context)
    (vars : variables_types) (expr : Expr.expr) : Expr.expr =
  let accessors, _ = make_vars_accessors ~prefix ctx vars in
  let u_vars, u_constrs =
    List.filter_map vars ~f:(fun (v, t) ->
        match t.qualifier with
        | VarUniversal constr ->
            let var_sort =
              get_variable_sort ctx t.var_type |> Option.value_exn
            in
            Some
              (Expr.mk_const_s ctx v var_sort, encode_bexpr ctx accessors constr)
        | _ -> None)
    |> List.unzip
  in
  mk_forall_expr ctx u_vars
    ((Boolean.mk_implies ctx (Boolean.mk_and ctx u_constrs)) expr)

(** Wraps an expression in existential quantification for all state variables in
    vars *)
