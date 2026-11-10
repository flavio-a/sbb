open Ir.Types
open Ir.Expr_gen
open Ir.Distribution
open Base

(* Identifiers *)

let ident ?idx ?(qualifier = VarProgram) (id : string) (tau : basic_var_type) :
    annotated_identifier =
  { id; idx; tau = { var_type = TBasic tau; qualifier } }

let size_ident (id : string) : annotated_identifier =
  ident ~qualifier:VarSize id TInteger

let dist_ident ?(qualifier = VarUniversal) (id : string) (tau : basic_var_type)
    : annotated_identifier =
  { id; idx = None; tau = { var_type = TDistribution tau; qualifier } }

(* Expressions *)

let id_e (x : annotated_identifier) : 'd typed_expr =
  { expr = Id x; tau = get_basic_type x.tau.var_type |> Option.value_exn }

let var_e ?idx ?qualifier (id : string) (tau : basic_var_type) : 'd typed_expr =
  id_e (ident ?idx ?qualifier id tau)

let bind_var (id : string) (tau : basic_var_type) : 'd typed_expr =
  var_e ~qualifier:VarBind id tau

let int_e ?(tau = TInteger) (n : int) : 'd typed_expr = { expr = ValI n; tau }

let int_lit (n : int) : 'd typed_expr =
  int_e ~tau:(TIntegerBounded (BConst n)) n

let bool_e (b : bool) : 'd typed_expr = { expr = ValB b; tau = TBoolean }
let real_e (r : float) : 'd typed_expr = { expr = ValR r; tau = TReal }

let unop_at (op : expr_un_op) (tau : basic_var_type) (e : 'd typed_expr) :
    'd typed_expr =
  { expr = Unop (op, e); tau }

let unop (op : expr_un_op) (e : 'd typed_expr) : 'd typed_expr =
  unop_at op (get_unop_result_type op e.tau |> Or_error.ok_exn) e

let binop_at (op : expr_bin_op) (tau : basic_var_type) (a : 'd typed_expr)
    (b : 'd typed_expr) : 'd typed_expr =
  { expr = Binop (op, a, b); tau }

let binop (op : expr_bin_op) (a : 'd typed_expr) (b : 'd typed_expr) :
    'd typed_expr =
  binop_at op (get_binop_result_type op a.tau b.tau |> Or_error.ok_exn) a b

let ternary (tau : basic_var_type) (guard : 'd typed_expr)
    (then_ : 'd typed_expr) (else_ : 'd typed_expr) : 'd typed_expr =
  { expr = TernaryOp (guard, then_, else_); tau }

let pair (a : 'd typed_expr) (b : 'd typed_expr) : 'd typed_expr =
  binop_at Comma (TPair (a.tau, b.tau)) a b

let fst_e (e : 'd typed_expr) : 'd typed_expr =
  unop_at First (first_type e.tau |> Option.value_exn) e

let snd_e (e : 'd typed_expr) : 'd typed_expr =
  unop_at Second (second_type e.tau |> Option.value_exn) e

(* Distributions *)

let dist_var ?qualifier (id : string) (tau : basic_var_type) : distribution =
  Id (dist_ident ?qualifier id tau)

let bind_exn (x : string) (mu : distribution) (e : pure_expr) : distribution =
  mk_bind x mu e |> Or_error.ok_exn
