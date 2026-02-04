(* Description and utilities of SMT-solver states. *)

open Encode_expr
open Program_states
open Ir.Expr
open Base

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
