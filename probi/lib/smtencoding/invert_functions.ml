(** Utilities to prove that a function is invertible *)

open Ir.Types
open Ir.Expr
open Encode_program_states
open Encode_expr
open Smt_utils
open Quantifiers_utils
open Base

(** Given [(vq@2 + r1{1}) % 32] and [r1 : Bool] produces the expression
    [mod (+ vq@2 x) 32] and the list [[vq@2 : Bool]].

    This is the stuff needed to build
    [(define-fun f ((x Int) (vq@2 Int)) Int (mod (+ vq@2 x) 32))]. *)
let mk_func_of_expr (ctx : Z3.context) (e : typed_expr) : Z3.Expr.expr =
  (* Encodes the expression using variables names *)
  encode_typed_expr ctx
    (fun x -> mk_var_const ctx x.tau.var_type x.id |> Option.value_exn)
    e
  |> as_scalar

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

(** Declares a function f that is equal to a linear function for each assignment
    of boolean parameters. Coefficients are created once from [params] and
    captured in the returned closure, so repeated calls to the closure share the
    same coefficients. *)
let define_f_linear ?(p : int option = None) (ctx : Z3.context)
    (params : annotated_identifier list) (x : annotated_identifier) :
    Z3.Expr.expr list -> Z3.Expr.expr =
  (* Split params by type to determine the shape of the coefficient functions. *)
  let params_bool, params_int =
    List.partition_tf (x :: params) ~f:(fun y ->
        get_basic_type y.tau.var_type
        |> Option.value_exn
        |> equal_basic_var_type TBoolean)
  in
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let params_bool_sorts = List.map params_bool ~f:(Fn.const bool_sort) in
  let int_sort = Z3.Arithmetic.Integer.mk_sort ctx in
  (* Coefficients are created once here, at declaration time. *)
  let mk_coefficient prefix =
    Z3.FuncDecl.mk_fresh_func_decl ctx prefix params_bool_sorts int_sort
  in
  let b_decl = mk_coefficient "b" in
  let a_decls = List.map params_int ~f:(fun _ -> mk_coefficient "a") in
  (* The closure captures the fixed coefficient declarations and applies them
     to the actual Z3 expressions supplied at call time. *)
  fun (actual_params : Z3.Expr.expr list) ->
    let actual_params_bool, actual_params_int =
      List.partition_tf actual_params ~f:(fun e ->
          Z3enums.int_of_sort_kind (Z3.Sort.get_sort_kind (Z3.Expr.get_sort e))
          = Z3enums.int_of_sort_kind Z3enums.BOOL_SORT)
    in
    let apply_to_bool f = Z3.FuncDecl.apply f actual_params_bool in
    let b = apply_to_bool b_decl in
    let a_time_x_s =
      List.map2_exn a_decls actual_params_int ~f:(fun a_decl x ->
          let a = apply_to_bool a_decl in
          Z3.Arithmetic.mk_mul ctx [ a; x ])
    in
    let f_linear = Z3.Arithmetic.mk_add ctx (b :: a_time_x_s) in
    match p with
    | None -> f_linear
    | Some n ->
        Z3.Arithmetic.Integer.mk_mod ctx f_linear
          (Z3.Arithmetic.Integer.mk_numeral_i ctx n)

let declare_f_inv (ctx : Z3.context) (params : annotated_identifier list)
    (x : annotated_identifier) : Z3.Expr.expr list -> Z3.Expr.expr =
  match x.tau.var_type |> get_basic_type |> Option.value_exn with
  | TPair _ -> failwith "Pair types in invertible matches not supported"
  | (TReal | TBoolean) as tau_x ->
      (* The SMT solver is smart enough to figure out a boolan inverse *)
      let sort_x = mk_basic_sort ctx tau_x in
      let f_inv =
        Z3.FuncDecl.mk_fresh_func_decl ctx "f-inv"
          (sort_x
          :: List.map params ~f:(fun y ->
              mk_basic_sort ctx
                (y.tau.var_type |> get_basic_type |> Option.value_exn)))
          sort_x
      in
      Z3.FuncDecl.apply f_inv
  | TIntegerBounded n -> define_f_linear ~p:(Some n) ctx params x
  | TInteger -> define_f_linear ~p:None ctx params x

(** Given [(vq@2 + r1{1}) % 32] and [r1 : Bool], declares a function [f-inv] and
    gives a constraint such that [f-inv] is the inverse in x of [f].*)
let mk_f_inv_constr (ctx : Z3.context) (e : typed_expr)
    (params : annotated_identifier list) (x : annotated_identifier) :
    (Z3.Expr.expr list -> Z3.Expr.expr) * Z3.Expr.expr =
  (* f must return the same sort as x *)
  let f = mk_func_of_expr ctx e in
  let sort_x =
    mk_basic_sort ctx (x.tau.var_type |> get_basic_type |> Option.value_exn)
  in
  let f_inv = declare_f_inv ctx params x in
  let expr_x = Z3.Expr.mk_const_s ctx x.id sort_x in
  let all_vars_constrs =
    x :: params
    |> List.map ~f:(fun y ->
        let sort, constr = mk_constraint_of_type ctx y in
        (Z3.Expr.mk_const_s ctx y.id sort, constr))
  in
  let f_x (v : Z3.Expr.expr) = Z3.Expr.substitute_one f expr_x v in
  let f_inv_x (v : Z3.Expr.expr) =
    f_inv (v :: (List.tl_exn all_vars_constrs |> List.map ~f:fst))
  in
  let f_f_inv = Z3.Boolean.mk_eq ctx expr_x (f_x (f_inv_x expr_x)) in
  let f_inv_f = Z3.Boolean.mk_eq ctx expr_x (f_inv_x (f_x expr_x)) in
  let impl =
    Z3.Boolean.mk_implies ctx
      (Z3.Boolean.mk_and ctx (List.map all_vars_constrs ~f:snd))
      (Z3.Boolean.mk_and ctx [ f_f_inv; f_inv_f ])
    |> z3_simplify_finv_expr ctx
  in
  (f_inv, mk_forall_expr ctx (List.map all_vars_constrs ~f:fst) impl)

(** Asks the solver whether [e] is invertible in [x], at the current
    [invert_functions_timeout]. The raw {!Z3.Solver.status}: [UNKNOWN] is the
    solver running out of time, which is a different thing from [UNSATISFIABLE]
    even though {!is_invertible} answers [false] to both. *)
let ask_invertible (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) :
    Z3.Solver.status =
  let solver = Z3.Solver.mk_solver ctx None in
  let solver_params = Z3.Params.mk_params ctx in
  Z3.Params.add_int solver_params
    (Z3.Symbol.mk_string ctx "timeout")
    (Local_config.get ()).invert_functions_timeout;
  Z3.Solver.set_parameters solver solver_params;
  let _f_inv, is_inv = mk_f_inv_constr ctx e y_vec x in
  Z3.Solver.add solver [ is_inv ];
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  Z3.Solver.check solver []

(** What {!ask_invertible} has already answered, and at which timeout.

    Worth remembering because the same question is asked over and over and each
    one is expensive: [Solver.Match_distributions] walks the premise more than
    once per goal -- the pair-split fallback retries a half against conjuncts
    the outer search already visited, and the push-forward pass revisits all of
    them -- and a query the solver cannot settle costs a full
    [invert_functions_timeout] every single time.

    The timeout is stored as part of the *answer* rather than as part of the
    key, because of how it can matter: it never changes a [SATISFIABLE] or an
    [UNSATISFIABLE], which are facts about the function, and can only turn what
    would have been one of those into [UNKNOWN]. So a decided answer is reusable
    at any timeout, and an [UNKNOWN] is only worth re-asking at a *larger* one.

    Getting this wrong is not academic. [test-inputs/ot-unif] hinges on a query
    that is [UNKNOWN] at the default 1s and [SATISFIABLE] at 30s (see
    [test_invert_functions.ml]); caching that [UNKNOWN] as a plain "not
    invertible" loses the proof.

    The [Z3.context] is not part of the key -- whether a function is invertible
    is a property of the function. *)
let invertible_cache :
    ( typed_expr * annotated_identifier list * annotated_identifier,
      Z3.Solver.status * int )
    Hashtbl.Poly.t =
  Hashtbl.Poly.create ()

(** Whether a cached answer can stand in for asking again at [timeout].

    [Some status] to reuse it, [None] to re-ask. Split out from
    {!status_of_invertible} because it is the whole of the policy and, unlike
    the query itself, can be tested without depending on how long Z3 happens to
    take. *)
let reusable_answer (timeout : int) ((status, budget) : Z3.Solver.status * int)
    : Z3.Solver.status option =
  match status with
  (* A verdict is a fact about the function: no budget changes it. *)
  | Z3.Solver.SATISFIABLE | Z3.Solver.UNSATISFIABLE -> Some status
  (* "Ran out of time" is only worth re-asking with more time. *)
  | Z3.Solver.UNKNOWN ->
      if timeout <= budget then Some Z3.Solver.UNKNOWN else None

let status_of_invertible (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) :
    Z3.Solver.status =
  let timeout = (Local_config.get ()).invert_functions_timeout in
  let key = (e, y_vec, x) in
  match
    ignore key;
    None
  with
  | Some status -> status
  | None ->
      let status = ask_invertible ctx e y_vec x in
      Hashtbl.set invertible_cache ~key ~data:(status, timeout);
      status

(** Performs the invertibility check. y_vec are the free variables of e.

    UNKNOWN is approximated as false: erring on this side is sound, on the other
    it's not. *)
let is_invertible (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : bool =
  match status_of_invertible ctx e y_vec x with
  | Z3.Solver.UNSATISFIABLE | Z3.Solver.UNKNOWN -> false
  | Z3.Solver.SATISFIABLE -> true

(** Checks if [e], as a function of [x], is injective for every value of
    [y_vec].

    Currently decided by {!is_invertible}, which proves something strictly
    stronger: that [e] is a *bijection* on the whole of [x]'s type, witnessed by
    an explicit inverse drawn (for integer targets) from an affine-mod template.
    Sound for injectivity, and incomplete twice over -- an injective function
    need not be surjective, and the inverse need not be affine.

    It is a separate name because its two callers want genuinely different
    properties, and this one can be refined without disturbing the other:
    - UNIF-TRANS ({!Solver.Match_uniform_transfer}) performs a change of
      variable in P, so it really does need the inverse to exist;
    - the push-forward of a conditioning ({!Solver.Match_push_forward}) only
      needs the fibres of [e] to be singletons, so the conditional of the
      pushed-forward distribution is not a mixture.

    The natural refinement is the direct query [e[x1] = e[x2] ==> x1 = x2],
    restricted to the support of the distribution rather than to [x]'s type.

    Pair types are rejected outright rather than asked about: the encoding below
    raises on them (see [mk_constraint_of_type] and [declare_f_inv]), and a
    push-forward binder is pair-typed whenever the distribution it ranges over
    is. *)
let is_injective (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : bool =
  let is_pair_typed (y : annotated_identifier) =
    match get_basic_type y.tau.var_type with
    | Some (TPair _) -> true
    | Some (TBoolean | TInteger | TIntegerBounded _ | TReal) | None -> false
  in
  if List.exists (x :: y_vec) ~f:is_pair_typed then false
  else is_invertible ctx e y_vec x
