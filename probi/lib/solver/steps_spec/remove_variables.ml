open Ir.Expr
open Ir.Freevars
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base

(* Removes a variable from lambda if:
   - it doesn't occur free in gamma, p or q; or
   - TODO it only appears on the LHS in a definition in gamma *)
let remove_variables_inner ({ lambda; gamma; p; q } : goal) : goal * bool =
  let all_vars = union_list (fv p :: fv q :: List.map gamma ~f:fv_expr) in
  let appears qi = mem all_vars (to_identifier qi) in
  (* TODO *)
  let lambda' = List.filter lambda ~f:appears in
  ({ lambda = lambda'; gamma; p; q }, List.length lambda' < List.length lambda)

let remove_variables = fire_of_flag ~f:remove_variables_inner
