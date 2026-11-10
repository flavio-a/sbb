open Ir.Expr
open Ir.Freevars
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base

type iteration_state = {
  lambda_rest : quantified_identifier list;
  gamma_rest : typed_expr list;
  fv_set : var_set;
}

(* Updates the iteration state. Returns if the state was changed *)
let make_step (st : iteration_state) : iteration_state * bool =
  let { lambda_rest; gamma_rest; fv_set } = st in
  let intersect_fv_set s = inter s fv_set |> is_empty |> not in
  (* For each assertion in gamma_rest, if it has variables shared with fv_set then it should be added. *)
  let gamma_added, gamma_rest =
    List.partition_tf gamma_rest ~f:(fun e -> intersect_fv_set (fv_expr e))
  in
  let lambda_added, lambda_rest =
    List.partition_tf lambda_rest ~f:(fun qi -> intersect_fv_set (fv_qi qi))
  in
  if List.is_empty gamma_added && List.is_empty lambda_added then (st, false)
  else
    let new_fvs_list =
      List.map ~f:fv_expr gamma_added
      |> List.rev_map_append ~f:fv_qi lambda_added
    in
    ( { gamma_rest; lambda_rest; fv_set = union_list (fv_set :: new_fvs_list) },
      true )

let rec step_fixpoint (st : iteration_state) : iteration_state =
  let st', continue = make_step st in
  if continue then step_fixpoint st' else st'

(* Removes variables from lambda and expressions from gamma if they don't share
   variables with P and Q. *)
let remove_variables_inner (state : goal) : goal * bool =
  let { prog_vars; lambda; gamma; p; q } = state in
  let start_st =
    { lambda_rest = lambda; gamma_rest = gamma; fv_set = union (fv p) (fv q) }
  in
  let { lambda_rest; gamma_rest; _ } = step_fixpoint start_st in
  if List.is_empty gamma_rest && List.is_empty lambda_rest then (state, false)
  else
    let new_lambda =
      List.filter lambda ~f:(fun qi ->
          List.mem ~equal:equal_quantified_identifier lambda_rest qi |> not)
    in
    let new_gamma =
      List.filter gamma ~f:(fun e ->
          List.mem ~equal:equal_typed_expr gamma_rest e |> not)
    in
    ({ prog_vars; lambda = new_lambda; gamma = new_gamma; p; q }, true)

let remove_variables = fire_of_flag ~f:remove_variables_inner
