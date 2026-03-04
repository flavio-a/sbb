open Ir.Freevars
open State_t
open Base

(* Removes a variable from lambda if doesn't occur free in gamma, p or q. *)
let remove_variables_inner ({ lambda; gamma; p; q } : goal) : goal * bool =
  let all_vars =
    Set.union_list (module String) (fv p :: fv q :: List.map ~f:vars_expr gamma)
  in
  let not_appears qi =
    match qi with
    | QIUniversal (id, _) | QIExistential (id, _) | QIConditioning (id, _) ->
        Set.mem all_vars id |> not
  in
  let lambda' = List.filter lambda ~f:not_appears in
  ({ lambda = lambda'; gamma; p; q }, List.length lambda' < List.length lambda)

let remove_variables = Fired_utils.fire_of_flag ~f:remove_variables_inner
