(** Values used to define tests. Builds [Ir.Expr.typed_expr] and
    [Ir.Types.annotated_identifier] values directly (no parser involved),
    mirroring the shapes [Smtencoding.Invert_functions.is_invertible] sees when
    called from [Solver.Match_distributions] on real proof goals. *)

open Ir.Types
open Ir.Expr
open! Base

let ctx = Z3.mk_context []

let var ?(qualifier = VarProgram) (id : string) (tau : basic_var_type) :
    annotated_identifier =
  { id; idx = None; tau = { var_type = TBasic tau; qualifier } }

let id_e (x : annotated_identifier) : typed_expr =
  { expr = Id x; tau = get_basic_type x.tau.var_type |> Option.value_exn }

let vali (n : int) : typed_expr = { expr = ValI n; tau = TInteger }

let binop op (e1 : typed_expr) (e2 : typed_expr) : typed_expr =
  let tau = get_binop_result_type op e1.tau e2.tau |> Or_error.ok_exn in
  { expr = Binop (op, e1, e2); tau }

let ternary tau eg e1 e2 : typed_expr = { expr = TernaryOp (eg, e1, e2); tau }

let print_invertible ?timeout_ms (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) =
  let saved = Local_config.get () in
  Option.iter timeout_ms ~f:(fun invert_functions_timeout ->
      Local_config.init { saved with invert_functions_timeout });
  let result = Smtencoding.Invert_functions.is_invertible ctx e y_vec x in
  Local_config.init saved;
  result |> Bool.to_string |> Stdlib.print_endline

let print_injective (e : typed_expr) (y_vec : annotated_identifier list)
    (x : annotated_identifier) =
  Smtencoding.Invert_functions.is_injective ctx e y_vec x
  |> Bool.to_string |> Stdlib.print_endline
