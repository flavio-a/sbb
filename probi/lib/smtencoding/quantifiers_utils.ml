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

(** Wraps an expression in a existential quantification, taking care of empty
    list of variables. Uses defaults for all the extra parameters. *)
let mk_exists_expr (ctx : context) (e_vars : Expr.expr list) (expr : Expr.expr)
    : Expr.expr =
  if List.length e_vars = 0 then expr
  else
    Quantifier.expr_of_quantifier
      (Quantifier.mk_exists_const ctx e_vars expr None [] [] None None)

(** Wraps an expression in universal quantification for all universal variables
    in vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_universal_vars ~(prefix : string) (ctx : context)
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
              ( Expr.mk_const_s ctx v var_sort,
                encode_typed_expr ctx accessors constr )
        | _ -> None)
    |> List.unzip
  in
  mk_forall_expr ctx u_vars
    ((Boolean.mk_implies ctx (Boolean.mk_and ctx (List.map ~f:fst u_constrs)))
       expr)

(** Wraps an expression in existential quantification for all state variables in
    vars.

    ASSUMPTION: the accessors used in [expr] were produced by
    [Program_states.make_vars_accessors] with the same [prefix]. *)
let wrap_in_exists_state ~(prefix : string) (ctx : context)
    (vars : variables_types) (expr : Expr.expr) : Expr.expr =
  let prog_vars =
    List.filter_map vars ~f:(fun (v, t) ->
        if equal_var_qualifier VarProgram t.qualifier then
          let var_sort = get_variable_sort ctx t.var_type |> Option.value_exn in
          Some (Expr.mk_const_s ctx (prefix ^ v) var_sort)
        else None)
  in
  mk_exists_expr ctx prog_vars (z3_simplify_bexpr_expr ctx expr)
