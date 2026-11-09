(** Utilities to prove that a function is invertible *)

open Ir.Types
open Ir.Expr
open Encode_program_states
open Encode_expr
open Smt_utils
open Quantifiers_utils
open Base

(** Given [(vq + r1) % 32] and [r1 : Int] produces the expression
    [mod (+ vq x) 32].

    This is the stuff needed to build
    [(define-fun f ((x Int) (vq Int)) Int (mod (+ vq x) 32))]. *)
let mk_func_of_expr (ctx : Z3.context) (e : typed_expr) : Z3.Expr.expr =
  (* Encodes the expression using variables names *)
  encode_typed_expr ctx
    (fun x -> mk_var_const ctx x.tau.var_type x.id |> Option.value_exn)
    e
  |> as_scalar

(** The Z3 constant standing for the size variable [n]. It has the name and sort
    {!mk_func_of_expr} gives an occurrence of [n] (an [Int]), so that the [n] of
    a bound [Int[n]] and the [n] of a [% n] are the same constant. *)
let mk_size_const (ctx : Z3.context) (n : identifier) : Z3.Expr.expr =
  Z3.Arithmetic.Integer.mk_const_s ctx n

(** The Z3 term of a bound: a numeral, or the constant of a size. *)
let mk_bound_expr (ctx : Z3.context) (b : int_bound) : Z3.Expr.expr =
  match b with
  | BConst n -> Z3.Arithmetic.Integer.mk_numeral_i ctx n
  | BVar n -> mk_size_const ctx n

(** Given an annotated identifier, returns the Z3 sort of the variable as well
    as some constraint to force the value in the domain. *)
let mk_constraint_of_type (ctx : Z3.context) (x : annotated_identifier) :
    Z3.Sort.sort * Z3.Expr.expr =
  let tau_x = x.tau.var_type |> get_basic_type |> Option.value_exn in
  match tau_x with
  | TBoolean -> (Z3.Boolean.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TIntegerBounded b ->
      let int_sort = Z3.Arithmetic.Integer.mk_sort ctx in
      let expr_x = Z3.Expr.mk_const_s ctx x.id int_sort in
      let expr_0 = Z3.Arithmetic.Integer.mk_numeral_i ctx 0 in
      let expr_n = mk_bound_expr ctx b in
      ( int_sort,
        Z3.Boolean.mk_and ctx
          [
            Z3.Arithmetic.mk_le ctx expr_0 expr_x;
            Z3.Arithmetic.mk_lt ctx expr_x expr_n;
          ] )
  | TInteger -> (Z3.Arithmetic.Integer.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TReal -> (Z3.Arithmetic.Real.mk_sort ctx, Z3.Boolean.mk_true ctx)
  | TPair _ ->
      invalid_arg
        "mk_constraint_of_type: pair params are flattened by ask_invertible, \
         pair targets declined by is_invertible"

(** The Z3 constant standing for an identifier, of the sort of its type. *)
let mk_ident_const (ctx : Z3.context) (y : annotated_identifier) : Z3.Expr.expr
    =
  Z3.Expr.mk_const_s ctx y.id
    (mk_basic_sort ctx (y.tau.var_type |> get_basic_type |> Option.value_exn))

let is_bool_typed (y : annotated_identifier) : bool =
  get_basic_type y.tau.var_type
  |> Option.value_exn
  |> equal_basic_var_type TBoolean

(** The property asked of a candidate inverse [f_inv] of [f] in [x]:
    [x = f(f_inv(x)) /\ x = f_inv(f(x))].

    [f_inv] takes the value to invert followed by the actual [params]. Shared by
    {!search_inverse} and {!check_candidate}, which ask it with and without a
    quantifier respectively. *)
let inverse_property (ctx : Z3.context) ~(f : Z3.Expr.expr)
    ~(x : annotated_identifier) ~(params : annotated_identifier list)
    ~(f_inv : Z3.Expr.expr list -> Z3.Expr.expr) : Z3.Expr.expr =
  let expr_x = mk_ident_const ctx x in
  let f_x (v : Z3.Expr.expr) = Z3.Expr.substitute_one f expr_x v in
  let f_inv_x (v : Z3.Expr.expr) =
    f_inv (v :: List.map params ~f:(mk_ident_const ctx))
  in
  let f_f_inv = Z3.Boolean.mk_eq ctx expr_x (f_x (f_inv_x expr_x)) in
  let f_inv_f = Z3.Boolean.mk_eq ctx expr_x (f_inv_x (f_x expr_x)) in
  Z3.Boolean.mk_and ctx [ f_f_inv; f_inv_f ]

type affine_coefficients = { b : Z3.Expr.expr; a : Z3.Expr.expr list }
(** The coefficients of an affine inverse for an integer [x]:
    [f_inv(v, ys) = (b + a_x * v + Σ a_y * y) mod M], with one [a] for each
    integer among [x :: params], in that order.

    Each coefficient is a term over the constants of the boolean params, so that
    the inverse can pick different coefficients for each boolean assignment
    (that is how [(c ? m1 : m0) + x] is inverted). In {!search_inverse} the
    terms are unknown functions applied to those constants, in a candidate read
    back from a model they are [ite]s over them. *)

(** Applies affine coefficients to the actual arguments of [f_inv]. Only the
    integer arguments are multiplied: the boolean ones are already inside the
    coefficients. *)
let apply_affine (ctx : Z3.context) ~(modulus : Z3.Expr.expr option)
    (coeffs : affine_coefficients) (actual_params : Z3.Expr.expr list) :
    Z3.Expr.expr =
  let actual_params_int =
    List.filter actual_params ~f:(Fn.non Z3.Boolean.is_bool)
  in
  let a_time_x_s =
    List.map2_exn coeffs.a actual_params_int ~f:(fun a x ->
        Z3.Arithmetic.mk_mul ctx [ a; x ])
  in
  let f_linear = Z3.Arithmetic.mk_add ctx (coeffs.b :: a_time_x_s) in
  match modulus with
  | None -> f_linear
  | Some n -> Z3.Arithmetic.Integer.mk_mod ctx f_linear n

type search_instance = {
  f : Z3.Expr.expr;
  dom : Z3.Expr.expr;
  modulus : int option;
}
(** One quantified copy of the inverse search: [f] with the domain [dom] of its
    variables, inverted through an affine template taken [mod modulus] (no [mod]
    when [None]).

    The modulus is concrete on purpose: the search only ever runs at concrete
    moduli, and only {!check_candidate} sees a symbolic one. *)

(** The domain of [x :: params]: the conjunction of the constraints of their
    types. Symbolic bounds stay symbolic. *)
let mk_domain (ctx : Z3.context) ~(x : annotated_identifier)
    ~(params : annotated_identifier list) : Z3.Expr.expr =
  Z3.Boolean.mk_and ctx
    (List.map (x :: params) ~f:(fun y -> snd (mk_constraint_of_type ctx y)))

(** The bound of [x]'s type, which the affine inverse is taken modulo. *)
let bound_of_target (x : annotated_identifier) : int_bound option =
  match x.tau.var_type |> get_basic_type |> Option.value_exn with
  | TIntegerBounded b -> Some b
  | TInteger | TBoolean | TReal | TPair _ -> None

(** The single instance asking whether [e] is invertible in [x], the modulus
    being the bound of [x]'s type, which must be concrete. *)
let instance_of_expr (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) :
    search_instance =
  let modulus =
    match bound_of_target x with
    | Some (BConst n) -> Some n
    | Some (BVar _) ->
        invalid_arg
          "instance_of_expr: symbolic bound, see ask_invertible_affine"
    | None -> None
  in
  { f = mk_func_of_expr ctx e; dom = mk_domain ctx ~x ~params:y_vec; modulus }

(** A solver bounded by [invert_functions_timeout]. *)
let mk_timed_solver (ctx : Z3.context) : Z3.Solver.solver =
  let solver = Z3.Solver.mk_solver ctx None in
  let solver_params = Z3.Params.mk_params ctx in
  Z3.Params.add_int solver_params
    (Z3.Symbol.mk_string ctx "timeout")
    (Local_config.get ()).invert_functions_timeout;
  Z3.Solver.set_parameters solver solver_params;
  solver

(** Reads the coefficient function [decl] back from [model], as a nested [ite]
    over the boolean params.

    Each boolean assignment is evaluated separately, by applying [decl] to
    literals. Evaluating [decl] applied to the free boolean constants instead
    would let model completion pick a value for those constants, and silently
    return the coefficient for that one assignment only. *)
let coefficient_of_model (ctx : Z3.context) (model : Z3.Model.model)
    (bool_consts : Z3.Expr.expr list) (decl : Z3.FuncDecl.func_decl) :
    Z3.Expr.expr =
  let rec go (assigned : Z3.Expr.expr list) (rest : Z3.Expr.expr list) =
    match rest with
    | [] ->
        Z3.Model.eval model (Z3.FuncDecl.apply decl (List.rev assigned)) true
        |> Option.value_exn
    | c :: rest ->
        Z3.Boolean.mk_ite ctx c
          (go (Z3.Boolean.mk_true ctx :: assigned) rest)
          (go (Z3.Boolean.mk_false ctx :: assigned) rest)
  in
  go [] bool_consts

(** Every assignment of [n] booleans, as lists of Z3 literals. *)
let rec all_bool_assignments (ctx : Z3.context) (n : int) :
    Z3.Expr.expr list list =
  if n = 0 then [ [] ]
  else
    let rest = all_bool_assignments ctx (n - 1) in
    List.concat_map
      [ Z3.Boolean.mk_true ctx; Z3.Boolean.mk_false ctx ]
      ~f:(fun lit -> List.map rest ~f:(fun tl -> lit :: tl))

(** Bounds every coefficient function in [decls] to [-(m-1) .. m-1] for every
    boolean assignment, [m] the smallest of [moduli]: one modulus per instance,
    [None] for an instance without a mod.

    Under [mod m] a coefficient only matters modulo [m], so with a single
    modulus this rules out no inverse. With several, it is what stops the solver
    from answering with coefficients that are right only modulo every one of
    them at once (CRT-style), such as [b = -60, a_x = -119] for [{3, 4, 5}],
    which no check against another modulus would accept.

    No bound at all unless every instance has a modulus: without a mod (a
    [TInteger] x) there is no range a coefficient can be reduced to, and since
    the coefficients are shared, bounding them could rule out the inverse of
    that instance. *)
let coefficient_bounds (ctx : Z3.context) ~(n_bools : int)
    ~(moduli : int option list) (decls : Z3.FuncDecl.func_decl list) :
    Z3.Expr.expr list =
  match Option.all moduli with
  | None | Some [] -> []
  | Some moduli ->
      let m = List.min_elt moduli ~compare:Int.compare |> Option.value_exn in
      let upper = Z3.Arithmetic.Integer.mk_numeral_i ctx (m - 1) in
      let lower = Z3.Arithmetic.Integer.mk_numeral_i ctx (-(m - 1)) in
      List.concat_map decls ~f:(fun decl ->
          List.map (all_bool_assignments ctx n_bools) ~f:(fun assignment ->
              let coeff = Z3.FuncDecl.apply decl assignment in
              Z3.Boolean.mk_and ctx
                [
                  Z3.Arithmetic.mk_le ctx lower coeff;
                  Z3.Arithmetic.mk_le ctx coeff upper;
                ]))

(** Searches for an inverse of [f] in [x], one inverse shared by all
    [instances]:
    [exists f_inv. /\_i forall x, params. dom_i -> inverse_property].

    For an integer [x] the inverse is affine (see {!affine_coefficients}) and,
    on [SATISFIABLE], the coefficients found are returned as a candidate. A
    [SATISFIABLE] answer is a proof by itself at the moduli of the instances.
    When every instance has a modulus, the coefficients are bounded (see
    {!coefficient_bounds}). For a boolean or real [x] the inverse is an
    uninterpreted function, the solver is smart enough to find it, and there is
    no candidate. *)
let search_inverse (ctx : Z3.context) ~(params : annotated_identifier list)
    ~(x : annotated_identifier) (instances : search_instance list) :
    Z3.Solver.status * affine_coefficients option =
  let vars = List.map (x :: params) ~f:(mk_ident_const ctx) in
  (* The inverse, given the modulus of an instance, constraints on its unknowns,
     and how to read it back from a model. *)
  let f_inv_of_instance, constraints, read_candidate =
    match x.tau.var_type |> get_basic_type |> Option.value_exn with
    | TPair _ ->
        invalid_arg "search_inverse: pair targets declined by is_invertible"
    | (TReal | TBoolean) as tau_x ->
        let sort_x = mk_basic_sort ctx tau_x in
        let f_inv =
          Z3.FuncDecl.mk_fresh_func_decl ctx "f-inv"
            (sort_x
            :: List.map params ~f:(fun y ->
                mk_basic_sort ctx
                  (y.tau.var_type |> get_basic_type |> Option.value_exn)))
            sort_x
        in
        (Fn.const (Z3.FuncDecl.apply f_inv), [], Fn.const None)
    | TIntegerBounded _ | TInteger ->
        let params_bool, params_int =
          List.partition_tf (x :: params) ~f:is_bool_typed
        in
        let bool_consts = List.map params_bool ~f:(mk_ident_const ctx) in
        let bool_sorts =
          List.map params_bool ~f:(Fn.const (Z3.Boolean.mk_sort ctx))
        in
        (* Created once, so all instances share the same coefficients. *)
        let mk_coefficient prefix =
          Z3.FuncDecl.mk_fresh_func_decl ctx prefix bool_sorts
            (Z3.Arithmetic.Integer.mk_sort ctx)
        in
        let b_decl = mk_coefficient "b" in
        let a_decls = List.map params_int ~f:(fun _ -> mk_coefficient "a") in
        let coeffs =
          {
            b = Z3.FuncDecl.apply b_decl bool_consts;
            a =
              List.map a_decls ~f:(fun a_decl ->
                  Z3.FuncDecl.apply a_decl bool_consts);
          }
        in
        let f_inv_of_instance (instance : search_instance) =
          apply_affine ctx
            ~modulus:
              (Option.map instance.modulus
                 ~f:(Z3.Arithmetic.Integer.mk_numeral_i ctx))
            coeffs
        in
        let constraints =
          coefficient_bounds ctx ~n_bools:(List.length params_bool)
            ~moduli:(List.map instances ~f:(fun i -> i.modulus))
            (b_decl :: a_decls)
        in
        let read_candidate model =
          let read = coefficient_of_model ctx model bool_consts in
          Some { b = read b_decl; a = List.map a_decls ~f:read }
        in
        (f_inv_of_instance, constraints, read_candidate)
  in
  let solver = mk_timed_solver ctx in
  Z3.Solver.add solver constraints;
  List.iter instances ~f:(fun instance ->
      let impl =
        Z3.Boolean.mk_implies ctx instance.dom
          (inverse_property ctx ~f:instance.f ~x ~params
             ~f_inv:(f_inv_of_instance instance))
        |> z3_simplify_finv_expr ctx
      in
      Z3.Solver.add solver [ mk_forall_expr ctx vars impl ]);
  (* Stdlib.print_endline (Z3.Solver.to_string solver); *)
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE ->
      let model = Z3.Solver.get_model solver |> Option.value_exn in
      (Z3.Solver.SATISFIABLE, read_candidate model)
  | (Z3.Solver.UNSATISFIABLE | Z3.Solver.UNKNOWN) as status -> (status, None)

(** Checks that [candidate], taken [mod modulus], is an inverse of [f] in [x] on
    [dom], under [assumptions]: asks for a counterexample to
    {!inverse_property}, without quantifiers.

    [UNSATISFIABLE] means the candidate is verified. The modulus is a Z3 term,
    so it can be symbolic, which the search cannot handle. *)
let check_candidate (ctx : Z3.context) ~(f : Z3.Expr.expr) ~(dom : Z3.Expr.expr)
    ~(x : annotated_identifier) ~(params : annotated_identifier list)
    ~(modulus : Z3.Expr.expr option) ~(assumptions : Z3.Expr.expr list)
    (candidate : affine_coefficients) : Z3.Solver.status =
  let solver = mk_timed_solver ctx in
  let property =
    inverse_property ctx ~f ~x ~params
      ~f_inv:(apply_affine ctx ~modulus candidate)
    |> z3_simplify_finv_expr ctx
  in
  Z3.Solver.add solver (assumptions @ [ dom; Z3.Boolean.mk_not ctx property ]);
  Z3.Solver.check solver []

(** Whether [e] is invertible in an integer [x] when [sizes] are symbolic.

    The search can't handle a symbolic modulus: with one, it is nonlinear
    integer arithmetic under a quantifier, and Z3 answered [unknown] on every
    try, even the plain one-time pad at a 30s timeout. So it runs at the
    concrete [invert_functions_symbolic_moduli] instead, every size set to the
    same [M] in each instance. The candidate it finds is then checked against
    the sizes themselves, assuming only [n >= 1]: that is quantifier-free, and
    cheap (~0.1-0.5s). Only the check is a proof: the search is a heuristic, so
    [SATISFIABLE] is answered only when the check verifies the candidate, and a
    candidate it rejects is [UNKNOWN].

    The check needs the integer params bounded by their types ([Int[n]]):
    without the bounds it was [unknown] for [(c ? m1 : m0) + x] whatever the Z3
    tactic.

    The sizes are not params: in the search they are the [M] of each instance,
    and in the check free constants. A [b + a_n * n] in the inverse is therefore
    just a constant [b] at each [M].

    A boolean or real [x] has neither the affine template nor its [mod], so none
    of this is needed: it goes to {!ask_invertible_uninterpreted}. *)
let ask_invertible_affine (ctx : Z3.context) (e : typed_expr)
    ~(sizes : identifier list) ~(params : annotated_identifier list)
    (x : annotated_identifier) : Z3.Solver.status =
  let f = mk_func_of_expr ctx e in
  let dom = mk_domain ctx ~x ~params in
  let size_consts = List.map sizes ~f:(mk_size_const ctx) in
  let instance_at (m : int) : search_instance =
    let at_m expr =
      Z3.Expr.substitute expr size_consts
        (List.map size_consts
           ~f:(Fn.const (Z3.Arithmetic.Integer.mk_numeral_i ctx m)))
    in
    let modulus =
      Option.map (bound_of_target x) ~f:(function BConst n -> n | BVar _ -> m)
    in
    { f = at_m f; dom = at_m dom; modulus }
  in
  let moduli = (Local_config.get ()).invert_functions_symbolic_moduli in
  match search_inverse ctx ~params ~x (List.map moduli ~f:instance_at) with
  | Z3.Solver.SATISFIABLE, Some candidate -> (
      let assumptions = List.map size_consts ~f:(mk_size_constraint ctx) in
      let modulus = Option.map (bound_of_target x) ~f:(mk_bound_expr ctx) in
      match
        check_candidate ctx ~f ~dom ~x ~params ~modulus ~assumptions candidate
      with
      | Z3.Solver.UNSATISFIABLE -> Z3.Solver.SATISFIABLE
      | Z3.Solver.SATISFIABLE | Z3.Solver.UNKNOWN -> Z3.Solver.UNKNOWN)
  | Z3.Solver.SATISFIABLE, None ->
      invalid_arg
        "ask_invertible_affine: the search for an integer x always reads back \
         a candidate"
  | ((Z3.Solver.UNSATISFIABLE | Z3.Solver.UNKNOWN) as status), _ -> status

(** The symbolic search for a boolean or real [x], whose inverse is an
    uninterpreted function: the sizes only occur in the domains of the params
    ([0 <= y < n]), never under a [mod], so the quantified search copes with
    them as they are, and its [SATISFIABLE] is a proof for every size.

    The sizes are params here, unlike in {!ask_invertible_affine}: they must be
    quantified universally, with [n >= 1] in the domain, and be arguments of the
    inverse, which may depend on them. Left as free constants they would be read
    existentially, proving invertibility only for some [n]. *)
let ask_invertible_uninterpreted (ctx : Z3.context) (e : typed_expr)
    ~(sizes : identifier list) ~(params : annotated_identifier list)
    (x : annotated_identifier) : Z3.Solver.status =
  let size_params =
    List.map sizes ~f:(fun n ->
        {
          id = n;
          idx = None;
          tau = { var_type = TBasic TInteger; qualifier = VarSize };
        })
  in
  let params = size_params @ params in
  let dom =
    Z3.Boolean.mk_and ctx
      (List.map sizes ~f:(fun n -> mk_size_constraint ctx (mk_size_const ctx n))
      @ [ mk_domain ctx ~x ~params ])
  in
  search_inverse ctx ~params ~x
    [ { f = mk_func_of_expr ctx e; dom; modulus = None } ]
  |> fst

(** Asks the solver whether [e] is invertible in [x], at the current
    [invert_functions_timeout]. The raw {!Z3.Solver.status}: [UNKNOWN] is the
    solver running out of time, which is a different thing from [UNSATISFIABLE]
    even though {!is_invertible} answers [false] to both.

    With concrete sizes only, the search alone decides: there is no candidate to
    check. A symbolic size, in the type of [x] or of a param or as a param
    itself (the [n] of a [% n]), goes to {!ask_invertible_affine} for an integer
    [x] and to {!ask_invertible_uninterpreted} for a boolean or real one.

    A pair-typed param is split into its scalar leaves
    ({!Encode_program_states.scalar_leaves_of_identifier}): being invertible for
    every value of a pair is being invertible for every value of each of its
    components, and the leaves are the very constants the encoding of [e]
    resolves [fst y] / [snd y] to. Everything downstream (domain, quantified
    variables, arguments of the inverse) then only sees scalars. [x] must be a
    scalar, see {!is_invertible}. *)
let ask_invertible (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) :
    Z3.Solver.status =
  let sizes =
    List.filter y_vec ~f:is_size_variable
    |> List.map ~f:(fun n -> n.id)
    |> List.append
         (List.concat_map (x :: y_vec) ~f:(fun y ->
              size_vars_of_var_type y.tau.var_type))
    |> List.dedup_and_sort ~compare:compare_identifier
  in
  let params =
    List.filter y_vec ~f:(Fn.non is_size_variable)
    |> List.concat_map ~f:scalar_leaves_of_identifier
  in
  match
    (List.is_empty sizes, x.tau.var_type |> get_basic_type |> Option.value_exn)
  with
  | true, _ ->
      (* No size variables here, so [params] is all of [y_vec], flattened. *)
      search_inverse ctx ~params ~x [ instance_of_expr ctx e params x ] |> fst
  | false, (TBoolean | TReal) ->
      ask_invertible_uninterpreted ctx e ~sizes ~params x
  | false, (TIntegerBounded _ | TInteger | TPair _) ->
      ask_invertible_affine ctx e ~sizes ~params x

(** What {!ask_invertible} has already answered, and at which timeout.

    Worth remembering because the same question is asked over and over and each
    one is expensive.

    The timeout is stored as part of the *answer* rather than as part of the
    key, because of how it can matter: it never changes a [SATISFIABLE] or an
    [UNSATISFIABLE], which are facts about the function, and can only turn what
    would have been one of those into [UNKNOWN]. So a decided answer is reusable
    at any timeout, and an [UNKNOWN] is only worth re-asking at a *larger* one.
*)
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
  let answer = Hashtbl.find invertible_cache key in
  match Option.( >>= ) answer (reusable_answer timeout) with
  | Some status -> status
  | None ->
      let status = ask_invertible ctx e y_vec x in
      Hashtbl.set invertible_cache ~key ~data:(status, timeout);
      status

let is_pair_typed (y : annotated_identifier) : bool =
  (* y.tau.var_type |> get_basic_type |> Option.map ~f:is_pair_type |> Option.is_some *)
  match get_basic_type y.tau.var_type with
  | Some (TPair _) -> true
  | Some (TBoolean | TInteger | TIntegerBounded _ | TReal) | None -> false

(** Performs the invertibility check. y_vec are the free variables of e.

    UNKNOWN is approximated as false: erring on this side is sound, on the other
    it's not. *)
let is_invertible (ctx : Z3.context) (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : bool =
  if is_pair_typed x then false
  else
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
    - UNIF-TRANS (in [solver/distr_matching/uniform_transfer.ml]) performs a
      change of variable in P, so it really does need the inverse to exist;
    - the push-forward of a conditioning (in
      [solver/distr_matching/push_forward.ml]) only needs the fibres of [e] to
      be singletons, so the conditional of the pushed-forward distribution is
      not a mixture.

    The natural refinement is the direct query [e[x1] = e[x2] ==> x1 = x2],
    restricted to the support of the distribution rather than to [x]'s type. *)
let is_injective = is_invertible
