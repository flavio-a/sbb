(** The push-forward match as a set of alternatives to backtrack over, rather
    than as one more rule inside the distribution search.

    See the [.mli] for what this is for and how it differs from the inline
    wiring. *)

open Ir.Assertions
open Ir.Expr
open Ir.Distribution
open Ir.Transformations
open State_t
open Distr_matching
open Solve_steps
open Step_output_monad
open Step_output_monad.S.Let_syntax
open Base

(** A candidate goal produced by {!make_step_q_inner} is a [step_inner_output],
    because that function is written to be iterated over Q's *-conjuncts. Here
    each candidate is handed back to the search whole, so an unfinished pass is
    closed up the way {!make_all_steps_q_inner} closes it. *)
let goal_of_step_inner_output (out : step_inner_output) : goal =
  match out with
  | SIStop goal -> goal
  | SIContinue (_, { prog_vars; lambda; gamma; p; qs; idx = _ }) ->
      { prog_vars; lambda; gamma; p; q = Star qs |> aoat }

(** See the [.mli] for documentation. *)
let make_step_q_alternatives (ctx : Z3.context) (state : goal) :
    goal step_stmonad list =
  let { prog_vars; lambda; gamma; p; q } = state in
  let p = simplify_and_star p in
  let q = lift_exists_bunch (simplify_and_star q) in
  let state = { prog_vars; lambda; gamma; p; q } in
  let p_conjuncts = match is_star p with Some ps -> ps | None -> [ p ] in
  (* One match per premise conjunct, in premise order.

     [find_matching_distr] otherwise commits to the first conjunct that
     matches, which is the whole problem: a push-forward can justify a goal out
     of a conjunct the proof still needs. Restricting the search to one
     conjunct at a time turns that single choice into a list of choices for the
     caller to try in turn. The conjunct's own leftover comes back from the
     search; the others are spliced back in here, since they were never
     offered.

     Only *push-forward* matches are offered. A conjunct the ordinary rules can
     match is not an alternative to anything: the search has already been over
     the whole premise with them and taken what it could. Re-offering one is at
     best a step that has already happened -- and at worst does not terminate,
     since a match whose conjunct-level step makes no progress on its own hands
     back the very goal it came from. *)
  let matches_per_premise ~(allow_own_var_change : bool) (e : typed_expr)
      (mu : distribution) : distr_match_result list =
    List.filter_mapi p_conjuncts ~f:(fun j pj ->
        let search ~(push_forward : bool) =
          find_matching_distr ~restrict_to:pj ~push_forward
            ~allow_own_var_change ctx lambda gamma p e mu
        in
        match search ~push_forward:false with
        | Some _ -> None
        | None ->
            search ~push_forward:true
            |> Option.map ~f:(fun (found : distr_match_result) ->
                let others = List.filteri p_conjuncts ~f:(fun i _ -> i <> j) in
                { found with frame = found.frame @ others }))
  in
  (* A conditioning is justified by any of the expressions partitioning it, so
     those multiply the alternatives too. *)
  let matches_for_conditioning ~(allow_own_var_change : bool)
      ({ eta; _ } as cond : decorated_conditioning) : distr_match_result list =
    List.concat_map (partition_exprs cond) ~f:(fun e ->
        matches_per_premise ~allow_own_var_change e eta)
  in
  match q.p with
  | Dist (e, mu) ->
      matches_per_premise ~allow_own_var_change:true e mu
      |> List.map ~f:(apply_top_dist_match state)
  | Conditioning ({ v; p = q'; _ } as cond) ->
      matches_for_conditioning ~allow_own_var_change:q'.precise cond
      |> List.map ~f:(apply_top_conditioning_match state v)
  | Star qs ->
      (* Q-conjunct outer, premise conjunct inner, so the order the caller
         tries them in is deterministic. *)
      List.concat_mapi qs ~f:(fun idx q' ->
          let params = { prog_vars; lambda; gamma; p; qs; idx } in
          let applied f found = f found >>| goal_of_step_inner_output in
          match q'.p with
          | Dist (e, mu) ->
              matches_per_premise ~allow_own_var_change:true e mu
              |> List.map ~f:(applied (apply_dist_match params e mu))
          | Conditioning ({ p = q''; _ } as cond) ->
              matches_for_conditioning ~allow_own_var_change:q''.precise cond
              |> List.map ~f:(applied (apply_conditioning_match params))
          | Pure _ | Sure _ | Relational _ | And _ | Exist _ | Star _ -> [])
  | Pure _ | Sure _ | Relational _ | And _ | Exist _ -> []
