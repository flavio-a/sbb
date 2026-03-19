(** Utils to encode an Assertions.Syntax.aexpr in the SMT *)

open Ir.Types
open Ir.Expr
open Program_states
open Symbolic_probabilities
open Base

let encode_comma (ctx : Z3.context) tau1 (e1 : Z3.Expr.expr) tau2
    (e2 : Z3.Expr.expr) : Z3.Expr.expr * Z3.Sort.sort =
  let pair_sort = mk_basic_sort ctx (TPair (tau1, tau2)) in
  let mkpair = Z3.Datatype.get_constructors pair_sort |> List.hd_exn in
  (Z3.FuncDecl.apply mkpair [ e1; e2 ], pair_sort)

(** Returns a Z3 expression encoding the aexpr evaluated on state st.
    Identifiers are resolved using a function. *)
let encode_typed_expr (ctx : Z3.context)
    (resolve_id : annotated_identifier -> Z3.Expr.expr) =
  let bool_sort = Z3.Boolean.mk_sort ctx in
  let rec go (a : typed_expr) : Z3.Expr.expr * Z3.Sort.sort =
    match a.expr with
    | Id x ->
        let acc_x = resolve_id x in
        (acc_x, Z3.Expr.get_sort acc_x)
    | ValI v ->
        ( Z3.Arithmetic.Integer.mk_numeral_i ctx v,
          Z3.Arithmetic.Integer.mk_sort ctx )
    | ValB b -> (Z3.Boolean.mk_val ctx b, bool_sort)
    | ValR v ->
        ( Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string v),
          Z3.Arithmetic.Real.mk_sort ctx )
    | Unop (op, a) -> (
        let e, t = go a in
        match (op, Z3.Sort.get_sort_kind t) with
        | First, Z3enums.DATATYPE_SORT ->
            let accs = Z3.Datatype.get_accessors t |> List.hd_exn in
            let fst = List.nth_exn accs 0 in
            (Z3.FuncDecl.apply fst [ e ], Z3.FuncDecl.get_range fst)
        | Second, Z3enums.DATATYPE_SORT ->
            let accs = Z3.Datatype.get_accessors t |> List.hd_exn in
            let snd = List.nth_exn accs 1 in
            (Z3.FuncDecl.apply snd [ e ], Z3.FuncDecl.get_range snd)
        | Not, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_not ctx e, bool_sort)
        | _ -> raise (Invalid_argument "Invalid type of operands"))
    | Binop (op, a1, a2) -> (
        let e1, t1 = go a1 in
        let e2, t2 = go a2 in
        (* Comma is treated separately because it can work on operands of different types *)
        if equal_expr_bin_op op Comma then encode_comma ctx a1.tau e1 a2.tau e2
        else if not (Z3.Sort.equal t1 t2) then
          raise (Invalid_argument "Should not happen if typechecks")
        else
          match (op, Z3.Sort.get_sort_kind t1) with
          | Plus, Z3enums.INT_SORT | Plus, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_add ctx [ e1; e2 ], t1)
          | Minus, Z3enums.INT_SORT | Minus, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_sub ctx [ e1; e2 ], t1)
          | Times, Z3enums.INT_SORT | Times, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_mul ctx [ e1; e2 ], t1)
          | And, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_and ctx [ e1; e2 ], t1)
          | Or, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_or ctx [ e1; e2 ], t1)
          | Xor, Z3enums.BOOL_SORT -> (Z3.Boolean.mk_xor ctx e1 e2, t1)
          | Mod, Z3enums.INT_SORT -> (Z3.Arithmetic.Integer.mk_mod ctx e1 e2, t1)
          | Equal, _ -> (Z3.Boolean.mk_eq ctx e1 e2, bool_sort)
          | NotEqual, _ -> (Z3.Boolean.mk_distinct ctx [ e1; e2 ], bool_sort)
          | LessOrEqual, Z3enums.INT_SORT | LessOrEqual, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_le ctx e1 e2, bool_sort)
          | LessThan, Z3enums.INT_SORT | LessThan, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_lt ctx e1 e2, bool_sort)
          | GreaterOrEqual, Z3enums.INT_SORT | GreaterOrEqual, Z3enums.REAL_SORT
            ->
              (Z3.Arithmetic.mk_ge ctx e1 e2, bool_sort)
          | GreaterThan, Z3enums.INT_SORT | GreaterThan, Z3enums.REAL_SORT ->
              (Z3.Arithmetic.mk_gt ctx e1 e2, bool_sort)
          | _ -> raise (Invalid_argument "Invalid type of operands"))
    | TernaryOp (ag, a1, a2) ->
        let eg, _tg = go ag in
        let e1, t1 = go a1 in
        let e2, _t2 = go a2 in
        (* By typechecking we can assume sorts matches *)
        (Z3.Boolean.mk_ite ctx eg e1 e2, t1)
    | MarginalEq (mu, idx_list, mu') ->
        (encode_marginals_eq ctx mu idx_list mu', bool_sort)
    | ProbOf (mu, v) ->
        (probability_of_outcome ctx mu v, Z3.Arithmetic.Real.mk_sort ctx)
  in
  go

(** Returns a Z3 expression encoding the aexpr evaluated on state st (with given
    accessors) *)
let encode_typed_expr_accessors (ctx : Z3.context)
    (accessors : accessors_association) (a : typed_expr) : Z3.Expr.expr =
  let resolver x = Base.Hashtbl.find_exn accessors x.id in
  encode_typed_expr ctx resolver a |> fst

(** Simplifies a boolean expression *)
let z3_simplify_bexpr_expr ctx (e : Z3.Expr.expr) : Z3.Expr.expr =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "elim_ite") false;
  Z3.Params.add_bool params (Z3.Symbol.mk_string ctx "blast_distinct") true;
  Z3.Expr.simplify e (Some params)
