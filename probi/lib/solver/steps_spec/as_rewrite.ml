open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Freevars
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

type replacement = RExpr of typed_expr | RDistr of distribution
type def_equality = annotated_identifier * replacement

type local_goal = {
  gamma_rewritten : def_equality list;
  gamma : typed_expr list;
  p : assertion;
  q : assertion;
}
(** Internally in this step we split Γ in two.

    The invariant is that any variable defined in [gamma_rewritten] cannot
    appear anywhere else. *)

let fv_repl (r : replacement) : var_set =
  match r with RExpr e_r -> fv_expr e_r | RDistr mu_r -> fv_distribution mu_r

let is_def_eq (e : typed_expr) : (annotated_identifier * replacement) option =
  List.find_map ~f:Fn.id
    [
      (* A definitional equality is either an equality between expressions *)
      (let%bind e1, e2 = is_equality e in
       let%map x = is_id e1 in
       (x, RExpr e2));
      (* or a DistributionEq *)
      (let%bind mu1, mu2 = is_distribution_eq e in
       let%map x = is_distribution_id mu1 in
       (x, RDistr mu2));
    ]

let is_new_def_eq (vars_nondef : var_set) (gamma : typed_expr list)
    (e : typed_expr) :
    (annotated_identifier * replacement * typed_expr list) option =
  let%bind x, repl = is_def_eq e in
  (* Gets the list of the other gammas *)
  let gamma' = gamma |> List.filter ~f:(Fn.non (equal_typed_expr e)) in
  let gamma_vars = gamma' |> List.map ~f:fv_expr |> union_list in
  (* The identifier appears in vars_nondef or in some other gamma *)
  let%bind () =
    Option.some_if (mem vars_nondef x.id || mem gamma_vars x.id) ()
  in
  return (x, repl, gamma')

let apply_repl
    (repl_e : annotated_identifier -> typed_expr -> 'a -> 'a Or_error.t)
    (repl_mu : annotated_identifier -> distribution -> 'a -> 'a Or_error.t)
    (x : annotated_identifier) (r : replacement) (p : 'a) : 'a option =
  (match r with RExpr e_r -> repl_e x e_r p | RDistr mu_r -> repl_mu x mu_r p)
  |> Result.ok

let apply_repl_expr = apply_repl subst_var_expr replace_distr_expr
let apply_repl_assertion = apply_repl subst_var replace_distr

let apply_repl_distribution =
  apply_repl subst_var_distribution replace_distr_distribution

let apply_repl_def_equality (x : annotated_identifier) (subst : replacement)
    ((y, r_y) : def_equality) : def_equality option =
  match r_y with
  | RExpr e_y ->
      let%map e_y' = apply_repl_expr x subst e_y in
      (y, RExpr e_y')
  | RDistr mu_y ->
      let%map mu_y' = apply_repl_distribution x subst mu_y in
      (y, RDistr mu_y')

let expr_of_def_equality ((x, r_x) : def_equality) : typed_expr =
  match r_x with
  | RExpr e_x ->
      {
        expr = Binop (Equal, { expr = Id x; tau = e_x.tau }, e_x);
        tau = TBoolean;
      }
  | RDistr mu_x -> { expr = DistributionEq (Id x, mu_x); tau = TBoolean }

(** Goes through gamma in sequence. For any definition equality that finds,
    checks if the variable defined appears anywhere else. If so, rewrites it,
    otherwise continue going through gamma. *)
let rewrite_first_def_eq ({ gamma_rewritten; gamma; p; q } : local_goal) :
    local_goal option =
  let vars_nondef =
    union_list
      (fv p :: fv q :: List.map ~f:(fun (_, e) -> fv_repl e) gamma_rewritten)
  in
  let gamma = List.map gamma ~f:normalize_equalities in
  (* Finds the first definition equality in gamma that appears somewhere else *)
  let%bind x, r_x, gamma' =
    List.find_map gamma ~f:(is_new_def_eq vars_nondef gamma)
  in
  (* substitutes x with r_x in p and q *)
  let%bind p = apply_repl subst_var replace_distr x r_x p in
  let%bind q = apply_repl subst_var replace_distr x r_x q in
  (* substitutes x with r_x in gamma' *)
  let%bind gamma' = List.map gamma' ~f:(apply_repl_expr x r_x) |> Option.all in
  (* substitutes x with r_x in gamma_rewritten *)
  let%bind gamma_rewritten =
    List.map gamma_rewritten ~f:(apply_repl_def_equality x r_x) |> Option.all
  in
  (* adds the new def_equality to gamma_rewritten *)
  let gamma_rewritten' = (x, r_x) :: gamma_rewritten in
  return { gamma_rewritten = gamma_rewritten'; gamma = gamma'; p; q }

let as_rewrite_inner ({ prog_vars; lambda; gamma; p; q } : goal) : goal * bool =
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
      prog_vars;
      lambda;
      gamma = List.rev_map_append ~f:expr_of_def_equality gamma_rewritten gamma;
      p;
      q;
    },
    applied )

let as_rewrite = fire_of_flag ~f:as_rewrite_inner
