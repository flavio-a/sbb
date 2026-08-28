open Smtml
open Base

let mk_real_of_float (p : float) : Expr.t = Expr.value (Value.Real p)
let smt_0f = mk_real_of_float 0.0
let smt_1f = mk_real_of_float 1.0
let smt_simplify_prob_expr : Expr.t -> Expr.t = Expr.simplify

let mk_between_0_1 e : Expr.t =
  Expr.Bool.and_
    (Expr.relop Ty.Ty_real Ty.Relop.Le smt_0f e)
    (Expr.relop Ty.Ty_real Ty.Relop.Le e smt_1f)

let mk_null e : Expr.t = Expr.Bool.equal smt_0f e
let mk_nonnull e : Expr.t = Expr.Bool.distinct smt_0f e

(** [mk_euclid_mod e n] is [e mod n], the Euclidean remainder (always in
    [\[0, n)] for a positive [n]) -- matches [Ir.Expr]'s own reference semantics
    for [%] ([Base.Int.( % )]), and is what probi's [Mod] operator always means.
    Built from smtml's only integer remainder primitive ([Ty.Binop.Rem], which
    -- against the Z3 backend -- is truncating, negative for a negative
    dividend): standard identity, truncating remainder is already in [(-n, n)],
    so adding [n] exactly when negative lands it in [\[0, n)]. *)
let mk_euclid_mod (e : Expr.t) (n : Expr.t) : Expr.t =
  let r = Expr.binop Ty.Ty_int Ty.Binop.Rem e n in
  let r_neg =
    Expr.relop Ty.Ty_int Ty.Relop.Lt r (Expr.value (Value.Int Z.zero))
  in
  Expr.Bool.ite r_neg (Expr.binop Ty.Ty_int Ty.Binop.Add r n) r

(** Conjunction of a (possibly empty) list of boolean expressions.
    [Expr.Bool.and_] is only binary, so this folds; used anywhere a
    variable-length list of constraints needs to become one formula (quantifier
    guards, invertibility side-conditions, ...). *)
let mk_and_all (es : Expr.t list) : Expr.t =
  match es with
  | [] -> Expr.Bool.true_
  | e :: rest -> List.fold rest ~init:e ~f:Expr.Bool.and_

(** Disjunction of a (possibly empty) list of boolean expressions. Same
    rationale as [mk_and_all]. *)
let mk_or_all (es : Expr.t list) : Expr.t =
  match es with
  | [] -> Expr.Bool.false_
  | e :: rest -> List.fold rest ~init:e ~f:Expr.Bool.or_

(** Sum of a (possibly empty) list of real expressions. Same rationale as
    [mk_and_all]. *)
let mk_sum_all (es : Expr.t list) : Expr.t =
  match es with
  | [] -> smt_0f
  | e :: rest ->
      List.fold rest ~init:e ~f:(fun acc e ->
          Expr.binop Ty.Ty_real Ty.Binop.Add acc e)

(** Product of a (possibly empty) list of real expressions. Same rationale as
    [mk_and_all]. *)
let mk_mul_all (es : Expr.t list) : Expr.t =
  match es with
  | [] -> smt_1f
  | e :: rest ->
      List.fold rest ~init:e ~f:(fun acc e ->
          Expr.binop Ty.Ty_real Ty.Binop.Mul acc e)

let mk_sum_1 es : Expr.t = Expr.Bool.equal smt_1f (mk_sum_all es)

let prob_of_bernoulli (p : Expr.t) (b : bool) : Expr.t =
  if b then p
  else Expr.binop Ty.Ty_real Ty.Binop.Sub smt_1f p |> smt_simplify_prob_expr

(** Return a fresh gensym counter's next symbol of type [ty] with base name
    [prefix]. Used where the old code relied on [mk_fresh_func_decl]; smtml has
    no such primitive, so freshness is hand-rolled here. *)
let fresh_symbol =
  let counter = ref 0 in
  fun (ty : Ty.t) (prefix : string) : Symbol.t ->
    Int.incr counter;
    Symbol.make_const ty (Printf.sprintf "%s-%d" prefix !counter)

(** Return an expression encoding that exactly one of the given boolean
    expressions is true *)
let mk_exactly_one (bool_exprs : Expr.t list) : Expr.t =
  let i0 = Expr.value (Value.Int (Z.of_int 0)) in
  let i1 = Expr.value (Value.Int (Z.of_int 1)) in
  let bool2int e = Expr.Bool.ite e i1 i0 in
  let sum =
    match List.map bool_exprs ~f:bool2int with
    | [] -> i0
    | e :: rest ->
        List.fold rest ~init:e ~f:(fun acc e ->
            Expr.binop Ty.Ty_int Ty.Binop.Add acc e)
  in
  Expr.Bool.equal i1 sum

(** Simplifies an expression defining the inverse of a function *)
let smt_simplify_finv_expr : Expr.t -> Expr.t = Expr.simplify

(** Simplifies a boolean expression *)
let smt_simplify_bexpr_expr : Expr.t -> Expr.t = Expr.simplify

module Z3Batch = Solver.Batch (Z3_mappings)
(** The solver backend used throughout the codebase. Centralized here so every
    library that needs to check satisfiability (currently just
    [Invert_functions]; [precise_assertions]/[solver] will too once ported)
    shares one instantiation rather than each re-declaring
    [Solver.Batch (Z3_mappings)]. *)
