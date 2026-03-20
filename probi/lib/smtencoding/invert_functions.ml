(** Utilities to prove that a function is invertible *)

open Ir.Types
open Ir.Expr
open Program_states
open Quantifiers_utils
open Encode_expr
open Base

(** Given [(vq@2 + r1{1}) % 32] and [r1 : Bool] produces the expression
    [mod (+ vq@2 x) 32] and the list [[vq@2 : Bool]].

    This is the stuff needed to build
    [(define-fun f ((x Int) (vq@2 Int)) Int (mod (+ vq@2 x) 32))]. *)
let mk_func_of_expr (ctx : Z3.context) (e : typed_expr) (x : identifier) :
    Z3.Expr.expr * annotated_identifier list =
  (* Encodes the expression using variables names *)
  let z3e, _ =
    encode_typed_expr ctx
      (fun x ->
        Z3.Expr.mk_const_s ctx x.id
          (get_variable_sort ctx x.tau.var_type |> Option.value_exn))
      e
  in
  let y_vec =
    fv_annotated_expr e
    |> List.filter ~f:(fun y -> not (equal_identifier x y.id))
  in
  (z3e, y_vec)

(** Given an annotated identifier, returns the Z3 sort of the variable as well
    as some constraint to force the value in the domain. *)
let mk_constraint_of_type (ctx : Z3.context) (x : annotated_identifier) :
    Z3.Sort.sort * Z3.Expr.expr =
  let tau_x = x.tau.var_type |> get_basic_type |> Option.value_exn in
  match tau_x with
  | TBoolean -> (Z3.Boolean.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TIntegerBounded n ->
      let int_sort = Z3.Arithmetic.Integer.mk_sort ctx in
      let expr_x = Z3.Expr.mk_const_s ctx x.id int_sort in
      let expr_0 = Z3.Arithmetic.Integer.mk_numeral_i ctx 0 in
      let expr_n = Z3.Arithmetic.Integer.mk_numeral_i ctx n in
      ( int_sort,
        Z3.Boolean.mk_and ctx
          [
            Z3.Arithmetic.mk_le ctx expr_0 expr_x;
            Z3.Arithmetic.mk_lt ctx expr_x expr_n;
          ] )
  | TInteger -> (Z3.Arithmetic.Integer.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TReal -> (Z3.Arithmetic.Real.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TPair _ -> failwith "Pair types in invertible matches not supported"

(** Given [(vq@2 + r1{1}) % 32] and [r1 : Bool], declares a function [f-inv] and
    gives a constraint such that [f-inv] is the inverse in x of [f].*)
let mk_f_inv (ctx : Z3.context) (e : typed_expr) (x : annotated_identifier) :
    Z3.FuncDecl.func_decl * Z3.Expr.expr =
  (* f must return the same sort as x *)
  let f, params = mk_func_of_expr ctx e x.id in
  let sort_x = get_variable_sort ctx x.tau.var_type |> Option.value_exn in
  let f_inv =
    Z3.FuncDecl.mk_fresh_func_decl ctx "f-inv"
      (sort_x
      :: List.map params ~f:(fun y ->
          get_variable_sort ctx y.tau.var_type |> Option.value_exn))
      sort_x
  in
  let expr_x = Z3.Expr.mk_const_s ctx x.id sort_x in
  let all_vars_constrs =
    x :: params
    |> List.map ~f:(fun y ->
        let sort, constr = mk_constraint_of_type ctx y in
        (Z3.Expr.mk_const_s ctx y.id sort, constr))
  in
  let f_x (v : Z3.Expr.expr) = Z3.Expr.substitute_one f expr_x v in
  let f_inv_x (v : Z3.Expr.expr) =
    Z3.FuncDecl.apply f_inv
      (v :: (List.tl_exn all_vars_constrs |> List.map ~f:fst))
  in
  let f_f_inv = Z3.Boolean.mk_eq ctx expr_x (f_x (f_inv_x expr_x)) in
  let f_inv_f = Z3.Boolean.mk_eq ctx expr_x (f_inv_x (f_x expr_x)) in
  let impl =
    Z3.Boolean.mk_implies ctx
      (Z3.Boolean.mk_and ctx (List.map all_vars_constrs ~f:snd))
      (Z3.Boolean.mk_and ctx [ f_f_inv; f_inv_f ])
  in
  (f_inv, mk_forall_expr ctx (List.map all_vars_constrs ~f:fst) impl)

(* Says that f is equal to a linear function for unknown coefficients. *)
let mk_f_linear (ctx : Z3.context) (f : Z3.FuncDecl.func_decl) (p : int option)
    : Z3.Expr.expr =
  let num_params = Z3.FuncDecl.get_arity f in
  let int_sort = Z3.Arithmetic.Integer.mk_sort ctx in
  let b = Z3.Expr.mk_fresh_const ctx "b" int_sort in
  let a_s =
    List.init num_params ~f:(fun _ -> Z3.Expr.mk_fresh_const ctx "a" int_sort)
  in
  let x_s =
    List.init num_params ~f:(fun i ->
        Z3.Expr.mk_const_s ctx ("x" ^ Int.to_string i) int_sort)
  in
  let f_appl = Z3.FuncDecl.apply f x_s in
  let linear =
    Z3.Arithmetic.mk_add ctx
      (b
      :: List.map2_exn a_s x_s ~f:(fun a x -> Z3.Arithmetic.mk_mul ctx [ a; x ])
      )
  in
  let linear =
    match p with
    | None -> linear
    | Some n ->
        Z3.Arithmetic.Integer.mk_mod ctx linear
          (Z3.Arithmetic.Integer.mk_numeral_i ctx n)
  in
  let f_linear = Z3.Boolean.mk_eq ctx f_appl linear in
  Z3.Quantifier.mk_forall_const ctx x_s f_linear None
    [ Z3.Quantifier.mk_pattern ctx [ f_appl ] ]
    [] None None
  |> Z3.Quantifier.expr_of_quantifier

(** Performs the invertibility check *)
let is_invertible (ctx : Z3.context) (e : typed_expr) (x : annotated_identifier)
    : bool =
  let solver = Z3.Solver.mk_simple_solver ctx in
  let solver_params = Z3.Params.mk_params ctx in
  Z3.Params.add_int solver_params (Z3.Symbol.mk_string ctx "timeout") 100;
  Z3.Solver.set_parameters solver solver_params;
  let f_inv, is_inv = mk_f_inv ctx e x in
  Z3.Solver.add solver [ is_inv ];
  (* The SMT solver is not always smart enough to find an inverse by itself.
     For integers we limit the search to linear functions. *)
  (match x.tau.var_type |> get_basic_type |> Option.value_exn with
  | TBoolean ->
      (* The SMT solver is smart enough to figure out a boolan inverse *)
      ()
  | TIntegerBounded n -> Z3.Solver.add solver [ mk_f_linear ctx f_inv (Some n) ]
  | TInteger -> Z3.Solver.add solver [ mk_f_linear ctx f_inv None ]
  | TReal | TPair _ -> (* Nah thanks *) ());
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  match Z3.Solver.check solver [] with
  | Z3.Solver.UNSATISFIABLE | Z3.Solver.UNKNOWN -> false
  | Z3.Solver.SATISFIABLE -> true
