(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open State_t
open Properties
open Distributions_utils
open Solve_goal_precise
open Base
open Base.Result
open Base.Result.Let_syntax

let c_unit_r (e : typed_expr) (mu : distribution) (v : identifier) :
    decorated_conditioning =
  let tau_v = output_type_of_distribution mu in
  let v_expr =
    {
      expr =
        Id
          {
            id = v;
            idx = None;
            tau = { var_type = TBasic tau_v; qualifier = VarConditioning };
          };
      tau = tau_v;
    }
  in
  {
    eta = mu;
    v;
    exprs = [ e ];
    p =
      Sure
        ({ expr = Binop (Equal, v_expr, e); tau = TBoolean }
        |> normalize_equalities)
      |> aoat;
  }

let c_frame ({ eta; v; exprs; p } : decorated_conditioning)
    (ps : assertion list) : assertion =
  Conditioning { eta; v; exprs; p = Star (p :: ps) |> aoat } |> aoat

type step_inner_param = {
  lambda : quantified_identifier list;
  gamma : typed_expr list;
  p : assertion;
  q' : assertion;  (** q' is the current scrutinee *)
  qs_before : assertion list;
      (** qs_before are the other *-conjoined assertions already scrutinized *)
  qs_after : assertion list;
      (** qs_after are the other *-conjoined assertions yet to scrutinize *)
}

type step_inner_output =
  | SIContinue of {
      lambda : quantified_identifier list;
      gamma : typed_expr list;
      p : assertion;
      q_out : assertion option;  (** q' is the assertion just scrutinized *)
      qs_before : assertion list;
          (** qs_before are the other *-conjoined assertions already scrutinized
          *)
      qs_after : assertion list;
          (** qs_after are the other *-conjoined assertions yet to scrutinize *)
    }
  | SIStop of goal

(** Makes a step on the selected element of a *-conjunct. *)
let rec make_step_q_inner (ctx : Z3.context) (vars : variables_environment)
    (params : step_inner_param) : step_inner_output or_failure =
  let { lambda; gamma; p; q'; qs_before; qs_after } = params in
  let rest_precise : bool =
    List.for_all qs_before ~f:is_precise && List.for_all qs_after ~f:is_precise
  in
  match q'.p with
  | Pure _ | Sure _ ->
      return
        (SIContinue { lambda; gamma; p; qs_before; q_out = Some q'; qs_after })
  | And _ ->
      (* Tries to merge ands of distributions *)
      let q_out = merge_and_dist q' in
      if is_and q_out |> Option.is_some then fail AndUnsolvable
      else
        make_step_q_inner ctx vars
          { lambda; gamma; p; qs_before; q' = q_out; qs_after }
  | Dist (e, mu) -> (
      (* Tries to find a matching distribution *)
      match find_matching_distr gamma e mu p with
      | None ->
          (* Not found: goes on *)
          return
            (SIContinue
               { lambda; gamma; p; qs_before; q_out = Some q'; qs_after })
      | Some (_p_match, _ps', unifiers) ->
          (* Found: unifies. *)
          (* applies the unifiers to Q and gamma *)
          let q'' = List.fold unifiers ~init:q' ~f:apply_unifier in
          let qs_before' =
            List.map qs_before ~f:(fun q ->
                List.fold unifiers ~init:q ~f:apply_unifier)
          in
          let qs_after' =
            List.map qs_after ~f:(fun q ->
                List.fold unifiers ~init:q ~f:apply_unifier)
          in
          let gamma' =
            List.map gamma ~f:(fun e ->
                List.fold unifiers ~init:e ~f:apply_unifier_expr)
          in
          (* If the rest is precise, C-UNIT-R + C-FRAME + top-level is conditioning *)
          if rest_precise then
            let q'_cond =
              let v' = fresh_name ~prefix:"vq" (fv q'') in
              c_unit_r e mu v'
            in
            let q'_framed =
              c_frame q'_cond (List.rev_append qs_before' qs_after')
            in
            return (SIStop { lambda; gamma = gamma'; p; q = q'_framed })
          else
            (* If rest is not precise, cry and go on *)
            return
              (SIContinue
                 {
                   lambda;
                   gamma = gamma';
                   p;
                   qs_before = qs_before';
                   q_out = Some q'';
                   qs_after = qs_after';
                 }))
  | Relational _ -> fail RelationalNotImplemented
  | Conditioning { eta; v = _; exprs; p = _ } -> (
      (* Q' is a conditioning: looks for a matching distribution in P *)
      match
        List.find_map exprs ~f:(fun e -> find_matching_distr gamma e eta p)
      with
      | None ->
          (* Not found: goes on *)
          return
            (SIContinue
               { lambda; gamma; p; qs_before; q_out = Some q'; qs_after })
      | Some (_p_match, _ps', unifiers) ->
          (* applies the unifiers to Q and gamma *)
          let q'' = List.fold unifiers ~init:q' ~f:apply_unifier in
          let qs_before' =
            List.map qs_before ~f:(fun q ->
                List.fold unifiers ~init:q ~f:apply_unifier)
          in
          let qs_after' =
            List.map qs_after ~f:(fun q ->
                List.fold unifiers ~init:q ~f:apply_unifier)
          in
          let gamma' =
            List.map gamma ~f:(fun e ->
                List.fold unifiers ~init:e ~f:apply_unifier_expr)
          in
          (* If the rest is precise, C-UNIT-R + C-FRAME + top-level is conditioning *)
          if rest_precise then
            let q'_cond = q'' |> is_conditioning |> Option.value_exn in
            let q'_framed =
              c_frame q'_cond (List.rev_append qs_before' qs_after')
            in
            return (SIStop { lambda; gamma = gamma'; p; q = q'_framed })
          else
            (* If rest is not precise, cry and go on *)
            return
              (SIContinue
                 {
                   lambda;
                   gamma = gamma';
                   p;
                   qs_before = qs_before';
                   q_out = Some q'';
                   qs_after = qs_after';
                 }))
  | Exist _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on an \
         exist (preprocess the assertion first)"
  | Star _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on a \
         star (normalize the assertion first)"

let rec make_all_steps_q_inner (ctx : Z3.context) (vars : variables_environment)
    (params : step_inner_param) : goal or_failure =
  match%bind make_step_q_inner ctx vars params with
  | SIStop state -> return state
  | SIContinue { lambda; gamma; p; q_out; qs_before; qs_after } -> (
      let qs_before' = Option.to_list q_out @ qs_before in
      match qs_after with
      | [] -> return { lambda; gamma; p; q = Star qs_before' |> aoat }
      | q' :: qs_after' ->
          make_all_steps_q_inner ctx vars
            {
              lambda;
              gamma;
              p;
              qs_before = qs_before';
              q';
              qs_after = qs_after';
            })

(** Expects state to be normalized *)
let make_step_q (ctx : Z3.context) (vars : variables_environment) (state : goal)
    : goal list or_failure =
  let lambda = state.lambda in
  let gamma = state.gamma in
  let p = simplify_and_star state.p in
  let q = lift_exists_bunch (simplify_and_star state.q) in
  match q.p with
  | Pure _ | Sure _ -> solve_goal_precise ctx vars state >>| Fn.const []
  | Dist (e, mu) -> (
      (* First tries to find a matching distribution *)
      match find_matching_distr gamma e mu p with
      | None ->
          (* If it can't find any, fallback to SMT *)
          solve_goal_precise ctx vars state >>| Fn.const []
      | Some (_, _, _) -> return [])
  | Relational _ -> fail RelationalNotImplemented
  | And _ ->
      (* Tries to merge ands of distributions *)
      let new_q = merge_and_dist q in
      if is_and new_q |> Option.is_some then fail AndUnsolvable
      else return [ { lambda; gamma; p; q = new_q } ]
  | Exist (x, tau_x, q') ->
      return
        [ { lambda = lambda @ [ QIExistential (x, tau_x) ]; gamma; p; q = q' } ]
  | Conditioning { eta; v; exprs; p = _q' } -> (
      (* Q is a conditioning: looks for a matching distribution in P and applies C-CONS *)
      match
        List.find_map exprs ~f:(fun e -> find_matching_distr gamma e eta p)
      with
      | Some (p_match, ps', unifiers) ->
          (* applies the unifiers to Q and gamma *)
          let q' = List.fold unifiers ~init:q ~f:apply_unifier in
          let gamma' =
            List.map gamma ~f:(fun e ->
                List.fold unifiers ~init:e ~f:apply_unifier_expr)
          in
          (* now eta in Q should be equal to mu *)
          (* C-UNIT-R if p_match is Dist *)
          let p_cond =
            match p_match with
            | DMDist (e, mu) ->
                let v' = fresh_name ~prefix:v (fv q') in
                c_unit_r e mu v'
            | DMConditioning cond -> cond
          in
          (* C-FRAME-L *)
          let p' = c_frame p_cond ps' in
          (* C-CONS *)
          let new_state =
            Steps_spec.C_cons.c_cons_inner ~only_invertible:false
              { lambda; gamma = gamma'; p = p'; q = q' }
          in
          return [ Option.value_exn new_state ]
      (* Fallback to SMT *)
      | None -> solve_goal_precise ctx vars state >>| Fn.const [])
  | Star qs ->
      let%map state' =
        make_all_steps_q_inner ctx vars
          {
            lambda;
            gamma;
            p;
            q' = List.hd_exn qs;
            qs_before = [];
            qs_after = List.tl_exn qs;
          }
      in
      [ state' ]
