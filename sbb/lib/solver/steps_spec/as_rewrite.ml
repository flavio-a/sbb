open Ir.Types
open Ir.Expr
open Ir.Replacements
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

type local_goal = { gamma : typed_expr list; p : assertion; q : assertion }
(** We only look at the stuff that is not guaranteed constant *)

(** Goes through gamma in sequence. For any definition equality of a
    non-condition variable that finds, rewrites it and then removes it from
    gamma.

    We don't rewrite condition variable because
    - they are rewritten directly at instantiation
    - they are only introduced as definition equalities by the solver (so they
      only appear in "controlled" ways)

    We don't rewrite size variables because types refer to them by name
    ([Int[n]]), so substituting them would leave stale references. *)
let rewrite_first_def_eq ({ gamma; p; q } : local_goal) : local_goal option =
  let gamma = List.map gamma ~f:normalize_equalities in
  let%bind e_x, x, r_x =
    List.find_map gamma ~f:(fun e ->
        let%bind x, r_x = is_def_eq e in
        Option.some_if
          (not (is_condition_variable x || is_size_variable x))
          (e, x, r_x))
  in
  (* Gets the list of the other gammas *)
  let gamma' = gamma |> List.filter ~f:(Fn.non (equal_typed_expr e_x)) in
  (* substitutes x with r_x in p and q *)
  let%bind p = apply_repl_assertion x r_x p in
  let%bind q = apply_repl_assertion x r_x q in
  (* substitutes x with r_x in gamma' *)
  let%bind gamma' = List.map gamma' ~f:(apply_repl_expr x r_x) |> Option.all in
  (* substitutes x with r_x in gamma_rewritten *)
  return { gamma = gamma'; p; q }

let as_rewrite_inner ({ prog_vars; lambda; gamma; p; q } : goal) : goal * bool =
  (* Makes the initial local goal with empty gamma_rewritten *)
  let initial_state = { gamma; p; q } in
  (* recursively applies rewrite_first_def_eq until it returns None. *)
  let rec go (state : local_goal) (applied : bool) : local_goal * bool =
    match rewrite_first_def_eq state with
    | None -> (state, applied)
    | Some new_state -> go new_state true
  in
  let { gamma; p; q }, applied = go initial_state false in
  ({ prog_vars; lambda; gamma; p; q }, applied)

let as_rewrite = fire_of_flag ~f:as_rewrite_inner
