(* Utils to work with symbolic expression representing probabilities *)

open Ir.Expr
open Program_states
open Base
open Base.Option.Let_syntax

let mk_real_of_float (ctx : Z3.context) (p : float) : Z3.Expr.expr =
  Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string p)

let z3_0f ctx = mk_real_of_float ctx 0.0
let z3_1f ctx = mk_real_of_float ctx 1.0
let z3_simplify_expr (e : Z3.Expr.expr) : Z3.Expr.expr = Z3.Expr.simplify e None

let z3_between_0_1 ctx e : Z3.Expr.expr =
  Z3.Boolean.mk_and ctx
    [
      Z3.Arithmetic.mk_le ctx (z3_0f ctx) e;
      Z3.Arithmetic.mk_le ctx e (z3_1f ctx);
    ]

let prob_of_bernoulli (ctx : Z3.context) (p : Z3.Expr.expr) (b : bool) :
    Z3.Expr.expr =
  if b then p else Z3.Arithmetic.mk_sub ctx [ z3_1f ctx; p ] |> z3_simplify_expr

(** Computes the probability of a given outcome for a given distribution *)
let probability_of_outcome (ctx : Z3.context) (mu : distribution)
    (v : Ir.Program_states.value) : Z3.Expr.expr =
  match (mu, v) with
  | BernoulliF p, BooleanV b ->
      let p = mk_real_of_float ctx p in
      prob_of_bernoulli ctx p b
  | BernoulliI x, BooleanV b ->
      let p = Z3.Arithmetic.Real.mk_const_s ctx x.id in
      prob_of_bernoulli ctx p b
  | Uniform n, IntegerV v ->
      if 0 <= v && v < n then
        Z3.Arithmetic.mk_div ctx (z3_1f ctx)
          (mk_real_of_float ctx (Float.of_int n))
      else z3_0f ctx
  | _ ->
      raise
        (Failure "Probabilities of unspecified distributions not implemented")

(** Checks whether two given symbolic expressions are equal for every value of
    universally quantified variables. *)
let equal_expr_forall (ctx : Z3.context) (vars : variables_types)
    (e1 : Z3.Expr.expr) (e2 : Z3.Expr.expr) : bool =
  (* This may be terrible performance idk *)
  let solver = Z3.Solver.mk_solver ctx None in
  let accessors = make_plain_accessors ctx vars in
  let e1_e2_eq = Z3.Boolean.mk_eq ctx e1 e2 in
  let uvars, constraints =
    vars
    |> List.filter_map ~f:(fun (v, v_type) ->
        match v_type with
        | { qualifier = VarUniversal v_constraints; var_type } ->
            get_variable_sort ctx var_type >>= fun s ->
            return (v, s, v_constraints)
        | _ -> None)
    |> List.map ~f:(fun (v, s, constr) ->
        ( Z3.Expr.mk_const_s ctx v s,
          Encode_expr.encode_bexpr ctx accessors constr ))
    |> List.unzip
  in
  let constraints_imply =
    Z3.Boolean.mk_implies ctx (Z3.Boolean.mk_and ctx constraints)
  in
  if List.is_empty uvars then Utils.is_sat solver [ e1_e2_eq ]
  else
    Utils.is_sat solver
      [
        Z3.Quantifier.expr_of_quantifier
          (Z3.Quantifier.mk_forall_const ctx uvars
             (constraints_imply e1_e2_eq)
             None [] [] None None);
      ]

(** Checks whether the given symbolic expressions is 0 for every value of
    universally quantified variables. *)
let equal_0_expr_forall (ctx : Z3.context) (vars : variables_types)
    (e : Z3.Expr.expr) : bool =
  equal_expr_forall ctx vars e (z3_0f ctx)

(** Checks if p => q is valid (for p, q expressions).

    Validity is checked by unsatisfiability of the negation. *)
let check_imply_valid (ctx : Z3.context) (solver : Z3.Solver.solver)
    (p : Z3.Expr.expr) (q : Z3.Expr.expr) : bool =
  Utils.is_unsat solver
    [ Z3.Boolean.mk_not ctx (Z3.Boolean.mk_implies ctx p q) ]
