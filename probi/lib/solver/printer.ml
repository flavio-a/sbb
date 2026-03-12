(** Printers for state_t *)

open Ir.Expr
open State_t
open Base
open Base.Printf

let string_of_goal ({ lambda; gamma; p; q } : goal) : string =
  let lambda_string =
    List.map lambda ~f:show_quantified_identifier |> String.concat ~sep:",\n  "
  in
  let gamma_string =
    List.map gamma ~f:(fun e -> show_expr e.expr) |> String.concat ~sep:",\n  "
  in
  let p_string = Ir.Printer.string_of_assertion p in
  let q_string = Ir.Printer.string_of_assertion q in
  sprintf " Lambda:\n  %s\n Gamma:\n  %s\n P: %s\n Q: %s" lambda_string
    gamma_string p_string q_string
