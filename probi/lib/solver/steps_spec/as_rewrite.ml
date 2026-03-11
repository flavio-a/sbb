open Ir.Types
open Ir.Expr
open Ir.Freevars
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

type def_equality = annotated_identifier * typed_expr

type local_goal = {
  gamma_rewritten : def_equality list;
  gamma : typed_expr list;
  p : assertion;
  q : assertion;
}
(** Internally in this step we split Γ in two.

    The invariant is that any variable defined in [gamma_rewritten] cannot
    appear anywhere else. *)

let is_new_def_eq (vars_nondef : var_set) (gamma : typed_expr list)
    (e : typed_expr) :
    (annotated_identifier * typed_expr * typed_expr list) option =
  (* e is an equality *)
  let%bind e1, e2 = is_equality e in
  (* The LHS is an id *)
  let%bind x = is_id e1 in
  (* The identifier doesn't appear in vars_nondef *)
  let%bind () = Option.some_if (mem vars_nondef x.id) () in
  (* Gets the list of the other gammas *)
  let gamma' = gamma |> List.filter ~f:(Fn.non (equal_typed_expr e)) in
  let gamma_vars = gamma' |> List.map ~f:fv_expr |> union_list in
  (* The identifier doesn't appear in any other gamma *)
  let%bind () = Option.some_if (mem gamma_vars x.id) () in
  return (x, e2, gamma')

let subst_var_def_equality (x : annotated_identifier) (subst : typed_expr)
    ((y, e_y) : def_equality) : def_equality Option.t =
  let%map e_y = subst_var_expr x subst e_y |> Result.ok in
  (y, e_y)

let expr_of_def_equality ((x, e_x) : def_equality) : typed_expr =
  { expr = Binop (Equal, { expr = Id x; tau = e_x.tau }, e_x); tau = TBoolean }

(** Goes through gamma in sequence. For any definition equality that finds,
    checks if the variable defined appears anywhere else. If so, rewrites it,
    otherwise continue going through gamma. *)
let rewrite_first_def_eq ({ gamma_rewritten; gamma; p; q } : local_goal) :
    local_goal option =
  let vars_nondef =
    union_list
      (fv p :: fv q :: List.map ~f:(fun (_, e) -> fv_expr e) gamma_rewritten)
  in
  let gamma = List.map gamma ~f:normalize_equalities in
  (* Finds the first definition equality in gamma that appears somewhere else *)
  let%bind x, e_x, gamma' =
    List.find_map gamma ~f:(is_new_def_eq vars_nondef gamma)
  in
  (* substitutes x with e_x in p and q *)
  let%bind p = subst_var x e_x p |> Result.ok in
  let%bind q = subst_var x e_x q |> Result.ok in
  (* substitutes x with e_x in gamma' *)
  let%bind gamma' =
    List.map gamma' ~f:(subst_var_expr x e_x) |> Or_error.all |> Result.ok
  in
  (* substitutes x with e_x in gamma_rewritten *)
  let%bind gamma_rewritten =
    List.map gamma_rewritten ~f:(subst_var_def_equality x e_x) |> Option.all
  in
  (* adds the new def_equality to gamma_rewritten *)
  let gamma_rewritten' = (x, e_x) :: gamma_rewritten in
  return { gamma_rewritten = gamma_rewritten'; gamma = gamma'; p; q }

let as_rewrite_inner ({ lambda; gamma; p; q } : goal) : goal * bool =
  (* Printer.string_of_goal { lambda; gamma; p; q } |> Stdlib.print_endline; *)
  (* Makes the initial local goal with empty gamma_rewritten *)
  let initial_state = { gamma_rewritten = []; gamma; p; q } in
  (* recursively applies rewrite_first_def_eq until it returns None. *)
  let rec go (state : local_goal) (applied : bool) : local_goal * bool =
    match rewrite_first_def_eq state with
    | None -> (state, applied)
    | Some new_state -> go new_state true
  in
  let { gamma_rewritten; gamma; p; q }, applied = go initial_state false in
  ( {
      lambda;
      gamma = List.rev_map_append ~f:expr_of_def_equality gamma_rewritten gamma;
      p;
      q;
    },
    applied )

let as_rewrite = fire_of_flag ~f:as_rewrite_inner
