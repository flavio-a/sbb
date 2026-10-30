open Ir.Types
open Ir.Freevars
open Ir.Expr
open Ir.Assertions
open Ir.Replacements
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

(* Two matches: no evars or def equality *)
type output_one =
  | NoEvar of { q : assertion; expr : typed_expr }
  | ExistsDefEq of { p' : assertion; q' : assertion; gamma' : typed_expr list }
  | DefEq of {
      p' : assertion;
      q' : assertion;
      gamma' : typed_expr list;
      expr : typed_expr;
    }

let contains_evars (vars : annotated_identifier list) : bool =
  List.exists ~f:is_existential_variable vars

let inspect_current (gamma : typed_expr list) (p : assertion)
    (qs : assertion list) (i : int) (q_curr : assertion) : output_one option =
  let q' =
    List.filteri qs ~f:(fun idx _ -> i <> idx) |> fun qs -> Star qs |> aoat
  in
  (* If q_curr is pure/sure *)
  let%bind e = is_sure_pure q_curr in
  let fv_e = fv_annotated_expr e in
  (* If it has no existential variables, we're done *)
  if not (contains_evars fv_e) then return (NoEvar { q = q'; expr = e })
  else
    (* e contains an evar, so we check if it's a definitional eq *)
    let%bind x, r_x = is_def_eq e in
    (* Size variables are never substituted: types refer to them by name *)
    let%bind () = Option.some_if (not (is_size_variable x)) () in
    (* We want to check if `P[x <- R]` contains evars: this happens iff
       1. `r_x` contains evars and
       2. `P` contains free occurences of `x` *)
    if contains_evars (fv_annotated_repl r_x) && mem (fv p) x.id then None
    else
      (* substitutes x with r_x in p, gamma and q *)
      let%bind p' = apply_repl_assertion x r_x p in
      let%bind gamma' =
        List.map gamma ~f:(apply_repl_expr x r_x) |> Option.all
      in
      let%bind q' = apply_repl_assertion x r_x q' in
      (* if we're defining an existential variable, the proof obligation
         `P ⊢ ?x = R` is vacuous. *)
      if is_existential_variable x then return (ExistsDefEq { p'; gamma'; q' })
      else return (DefEq { p'; gamma'; q'; expr = e })

(** Implements [P ⊢ |E| * Q] iff [P ⊢ |E|] and [P * |E| ⊢ Q], but only when this
    doesn't introduce existential variables in [P].

    Specifically, this means we only proceed if [|E|] has no evars or if it's a
    definition equality.
    - if [|E|] has no evars, we produce the two output goals [P ⊢ |E|] and
      [P * |E| ⊢ Q]
    - if [|E|] is a definition equality [|x = R|], we check if [P[x <- R]]
      contains evars. If not, we produce the two output goals [P ⊢ |E|] and
      [P[x <- R] ⊢ Q[x <- R]] (this is equivalent to applying AS-REWRITE in the
      second goal). *)
let sure_q (state : goal) : step_output =
  let { prog_vars; lambda; gamma; p; q } = state in
  (* Goes through Q looking for sure/pure assertions *)
  match is_star (sure_no_and q) with
  | None -> NotFired state
  | Some qs -> (
      match List.find_mapi qs ~f:(inspect_current gamma p qs) with
      | None -> NotFired state
      | Some (NoEvar { q; expr }) ->
          let sure_e = Sure expr |> aoat in
          Fired
            [
              { prog_vars; lambda; gamma; p; q = sure_e };
              { prog_vars; lambda; gamma; p = Star [ p; sure_e ] |> aoat; q };
            ]
      | Some (ExistsDefEq { p'; q'; gamma' }) ->
          Fired [ { prog_vars; lambda; gamma = gamma'; p = p'; q = q' } ]
      | Some (DefEq { p'; q'; gamma'; expr }) ->
          Fired
            [
              { prog_vars; lambda; gamma; p; q = Sure expr |> aoat };
              { prog_vars; lambda; gamma = gamma'; p = p'; q = q' };
            ])
