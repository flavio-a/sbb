(** Utils to encode an Assertions.Syntax.aexpr in the SMT *)

open Ir.Expr
open Base

type accessors_association = (identifier, Z3.Expr.expr) Hashtbl.t
(** Variables accessors: it's an association from identifiers to Z3 expressions
    that retrieves that value. *)

(** Returns a Z3 expression encoding the aexpr evaluated on state st (with given
    accessors) *)
let encode_typed_aexpr (ctx : Z3.context) (accessors : accessors_association) =
  let rec go (a : typed_aexpr) : Z3.Expr.expr * Z3.Sort.sort =
    match a.expr with
    | Id x ->
        let acc_x = Base.Hashtbl.find_exn accessors x.id in
        (acc_x, Z3.Expr.get_sort acc_x)
    | ValI v ->
        ( Z3.Arithmetic.Integer.mk_numeral_i ctx v,
          Z3.Arithmetic.Integer.mk_sort ctx )
    | ValB b -> (Z3.Boolean.mk_val ctx b, Z3.Boolean.mk_sort ctx)
    | ValR v ->
        ( Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string v),
          Z3.Arithmetic.Real.mk_sort ctx )
    | Binop (op, a1, a2) -> (
        let e1, t1 = go a1 in
        let e2, t2 = go a2 in
        if not (Z3.Sort.equal t1 t2) then
          raise (Invalid_argument "Should not happen if typechecks")
        else
          match (op, Z3.Sort.get_sort_kind t1) with
          | Plus, Z3enums.INT_SORT | Plus, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_add ctx [ e1; e2 ], t1)
          | Plus, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_or ctx [ e1; e2 ], t1)
          | Minus, Z3enums.INT_SORT | Minus, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_sub ctx [ e1; e2 ], t1)
          | Times, Z3enums.INT_SORT | Times, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_mul ctx [ e1; e2 ], t1)
          | Times, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_and ctx [ e1; e2 ], t1)
          | Xor, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_xor ctx e1 e2, t1)
          | Mod, Z3enums.INT_SORT -> (Z3.Arithmetic.Integer.mk_mod ctx e1 e2, t1)
          | Equal, Z3enums.INT_SORT
          | Equal, Z3enums.REAL_SORT
          | Equal, Z3enums.BOOL_SORT ->
              (Z3.Boolean.mk_eq ctx e1 e2, Z3.Boolean.mk_sort ctx)
          | _ -> raise (Invalid_argument "Invalid type of operands"))
    | TernaryOp (ag, a1, a2) ->
        let eg, _tg = go ag in
        let e1, t1 = go a1 in
        let e2, _t2 = go a2 in
        (* By typechecking we can assume sorts matches *)
        (Z3.Boolean.mk_ite ctx eg e1 e2, t1)
  in
  go

(** Returns a Z3 expression encoding the bexpr evaluated on state st (with given
    accessors) *)
let encode_bexpr (ctx : Z3.context) (accessors : accessors_association) =
  let rec go (b : bexpr) : Z3.Expr.expr =
    match b with
    | BTrue -> Z3.Boolean.mk_true ctx
    | Comparison (op, a1, a2) -> (
        let e1, t1 = encode_typed_aexpr ctx accessors a1 in
        let e2, t2 = encode_typed_aexpr ctx accessors a2 in
        if not (Z3.Sort.equal t1 t2) then
          raise (Invalid_argument "Should not happen if typechecks")
        else
          match (op, Z3.Sort.get_sort_kind t1) with
          | Equal, _ -> Z3.Boolean.mk_eq ctx e1 e2
          | NotEqual, _ -> Z3.Boolean.mk_distinct ctx [ e1; e2 ]
          | LessOrEqual, Z3enums.INT_SORT | LessOrEqual, Z3enums.REAL_SORT ->
              Z3.Arithmetic.mk_le ctx e1 e2
          | LessThan, Z3enums.INT_SORT | LessThan, Z3enums.REAL_SORT ->
              Z3.Arithmetic.mk_lt ctx e1 e2
          | GreaterOrEqual, Z3enums.INT_SORT | GreaterOrEqual, Z3enums.REAL_SORT
            ->
              Z3.Arithmetic.mk_ge ctx e1 e2
          | GreaterThan, Z3enums.INT_SORT | GreaterThan, Z3enums.REAL_SORT ->
              Z3.Arithmetic.mk_gt ctx e1 e2
          | _ -> raise (Invalid_argument "Invalid type of operands"))
    | BNot b ->
        let e = go b in
        Z3.Boolean.mk_not ctx e
    | BAnd (b1, b2) ->
        let e1 = go b1 in
        let e2 = go b2 in
        Z3.Boolean.mk_and ctx [ e1; e2 ]
    | BOr (b1, b2) ->
        let e1 = go b1 in
        let e2 = go b2 in
        Z3.Boolean.mk_or ctx [ e1; e2 ]
  in
  go

(** Simplifies a boolean expression *)
let z3_simplify_bexpr_expr ctx (e : Z3.Expr.expr) : Z3.Expr.expr =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "elim_ite") false;
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "blast_distinct") true;
  Z3.Expr.simplify e (Some params)
