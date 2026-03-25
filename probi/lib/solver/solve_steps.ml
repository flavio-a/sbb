(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open State_t
open Properties
open Match_distributions
open Solve_step_monad
open Solve_step_monad.S.Let_syntax
open Base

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
  qs : assertion list;
      (** the full *-conjunct list. In the output, q' is possibly replaced *)
  idx : int;  (** index of the current scrutinee *)
}

type step_inner_output =
  | SIContinue of bool * step_inner_param  (** bool = made progress *)
  | SIStop of goal

(** Makes a step on the selected element of a *-conjunct. *)
let make_step_q_inner (ctx : Z3.context) (_vars : variables_environment)
    (params : step_inner_param) : step_inner_output step_output =
  let { lambda; gamma; p; qs; idx } = params in
  let q' = List.nth_exn qs idx in
  let rest_precise = List.for_alli qs ~f:(fun i q -> i = idx || is_precise q) in
  (* Helper: replace element at idx in qs with q_new (or remove it if None) *)
  let replace_at qs q_new =
    List.mapi qs ~f:(fun i q -> if i = idx then q_new else q)
  in
  match q'.p with
  | Pure _ | Sure _ -> return (SIContinue (false, params))
  | Relational _ -> fail RelationalNotImplemented
  | And _ ->
      (* Tries to merge ands of distributions *)
      let q_out = merge_and_dist q' in
      if is_and q_out |> Option.is_some then fail AndUnsolvable
      else
        return
          (SIContinue (true, { lambda; gamma; p; qs = replace_at qs q_out; idx }))
  | Dist (e, mu) -> (
      (* Tries to find a matching distribution *)
      match find_matching_distr ctx lambda gamma p e mu with
      | None ->
          (* Not found: goes on *)
          return (SIContinue (false, params))
      | Some (_p_match, _ps', unifiers) ->
          (* Found: unifies. *)
          (* applies the unifiers to Q and gamma *)
          let q'' = apply_unifiers unifiers q' in
          let qs' = List.map qs ~f:(apply_unifiers unifiers) in
          let gamma' = List.map gamma ~f:(apply_unifiers_expr unifiers) in
          (* If the rest is precise, C-UNIT-R + C-FRAME + top-level is conditioning *)
          if rest_precise then
            let v' =
              fresh_name ~prefix:"vq"
                (Set.union (fv q')
                   (Set.of_list
                      (module String)
                      (List.map ~f:to_identifier lambda)))
            in
            let q'_cond = c_unit_r e mu v' in
            let qs_others = List.filteri qs' ~f:(fun i _ -> i <> idx) in
            let q'_framed = c_frame q'_cond qs_others in
            return (SIStop { lambda; gamma = gamma'; p; q = q'_framed })
          else (* If rest is not precise, cry and go on *)
            return
              (SIContinue
                 ( true,
                   { lambda; gamma = gamma'; p; qs = replace_at qs' q''; idx }
                 )))
  | Conditioning { eta; v = _; exprs; p = _ } -> (
      (* Q' is a conditioning: looks for a matching distribution in P *)
      match
        List.find_map exprs ~f:(fun e ->
            find_matching_distr ctx lambda gamma p e eta)
      with
      | None ->
          (* Not found: goes on *)
          return (SIContinue (false, params))
      | Some (_p_match, _ps', unifiers) ->
          (* applies the unifiers to Q and gamma *)
          let q'' = apply_unifiers unifiers q' in
          let qs' = List.map qs ~f:(apply_unifiers unifiers) in
          let gamma' = List.map gamma ~f:(apply_unifiers_expr unifiers) in
          (* If the rest is precise, C-FRAME + top-level is conditioning *)
          if rest_precise then
            let q'_cond = q'' |> is_conditioning |> Option.value_exn in
            let qs'_others = List.filteri qs' ~f:(fun i _ -> i <> idx) in
            let q'_framed = c_frame q'_cond qs'_others in
            return (SIStop { lambda; gamma = gamma'; p; q = q'_framed })
          else
            (* If rest is not precise, cry and go on *)
            return
              (SIContinue
                 ( true,
                   { lambda; gamma = gamma'; p; qs = replace_at qs' q''; idx }
                 )))
  | Exist _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on an \
         exist (preprocess the assertion first)"
  | Star _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on a \
         star (normalize the assertion first)"

(** Output is either a new goal (some progress was made), None (goal solved), or
    a reason for the failure of the goal resolution. *)
let make_all_steps_q_inner (ctx : Z3.context) (vars : variables_environment)
    (params : step_inner_param) : goal step_output =
  let n = List.length params.qs in
  let rec go (progress : bool) (params : step_inner_param) :
      (bool * goal) step_output =
    match%bind make_step_q_inner ctx vars params with
    | SIStop state -> return (true, state)
    | SIContinue (made_progress, { lambda; gamma; p; qs; idx }) ->
        let progress' = progress || made_progress in
        if idx + 1 >= n then
          return (progress', { lambda; gamma; p; q = Star qs |> aoat })
        else go progress' { lambda; gamma; p; qs; idx = idx + 1 }
  in
  let%bind progress, new_state = go false params in
  if progress then return new_state else fail QNotStep

(** Expects state to be normalized.

    Output is either a new goal (some progress was made), None (goal solved), or
    a reason for the failure of the goal resolution. *)
let make_step_q (ctx : Z3.context) (vars : variables_environment) (state : goal)
    : goal step_output =
  let lambda = state.lambda in
  let gamma = state.gamma in
  let p = simplify_and_star state.p in
  let q = lift_exists_bunch (simplify_and_star state.q) in
  match q.p with
  | Pure _ | Sure _ -> fail QNotStep
  | Dist (e, mu) -> (
      (* Tries to find a matching distribution: if found, the goal is solved *)
      match find_matching_distr ctx lambda gamma p e mu with
      (* If found, the goal is solved *)
      | Some (_, _, _) -> Solved
      | None -> fail QNotStep)
  | Relational _ -> fail RelationalNotImplemented
  | And _ ->
      (* Tries to merge ands of distributions *)
      let new_q = merge_and_dist q in
      if is_and new_q |> Option.is_some then fail AndUnsolvable
      else return { lambda; gamma; p; q = new_q }
  | Exist (x, tau_x, q') ->
      return
        { lambda = lambda @ [ QIExistential (x, tau_x) ]; gamma; p; q = q' }
  | Conditioning { eta; v; exprs; p = _q' } -> (
      (* Q is a conditioning: looks for a matching distribution in P and applies C-CONS *)
      match
        List.find_map exprs ~f:(fun e ->
            find_matching_distr ctx lambda gamma p e eta)
      with
      | Some (p_match, ps', unifiers) ->
          (* applies the unifiers to Q and gamma *)
          let q' = apply_unifiers unifiers q in
          let gamma' = List.map gamma ~f:(apply_unifiers_expr unifiers) in
          (* now eta in Q should be equal to mu *)
          (* C-UNIT-R if p_match is Dist *)
          let p_cond =
            match p_match with
            | DMDist (e, mu) ->
                let v' =
                  fresh_name ~prefix:v
                    (Set.union (fv q')
                       (Set.of_list
                          (module String)
                          (List.map ~f:to_identifier lambda)))
                in
                c_unit_r e mu v'
            | DMConditioning cond -> cond
          in
          (* C-FRAME-L *)
          let p' = c_frame p_cond ps' in
          (* C-CONS *)
          let new_state =
            Steps_spec.C_cons.c_cons_inner ~only_invertible:false
              { lambda; gamma = gamma'; p = p'; q = q' }
            |> Option.value_exn
          in
          return new_state
      (* Fallback to SMT *)
      | None -> fail QNotStep)
  | Star qs -> make_all_steps_q_inner ctx vars { lambda; gamma; p; qs; idx = 0 }

(* Filters out the first element that satisfies predicate [remove], or fails if
   some element before satisfies the [bad] predicate *)
let filter_first_or_fail ~(remove : 'a -> bool) ~(bad : 'a -> bool) :
    'a list -> ('a list * 'a option) option =
  let rec go (xs : 'a list) : ('a list * 'a option) option =
    match xs with
    | [] -> Some ([], None)
    | x :: xs ->
        if remove x then Some (xs, Some x)
        else if bad x then None
        else go xs |> Option.bind ~f:(fun (xs', x') -> Some (x :: xs', x'))
  in
  go

(** Instantiate a conditioning variable in Λ, transforming the goal in a list of
    goals. *)
let instantiate_conditioning_var (x : identifier) (mu : distribution)
    (state : goal) : goal list step_output =
  (* Removes x from lambda and checks that there are no existentials above x. *)
  let%bind new_lambda, _ =
    filter_first_or_fail state.lambda
      ~remove:(fun qi ->
        match qi with
        | QIConditioning (y, _) -> equal_identifier x y
        | _ -> false)
      ~bad:(fun qi -> match qi with QIExistential (_, _) -> true | _ -> false)
    |> of_option ~error:InstantiationNotPossible
  in
  let%bind x_domain =
    support_of_finite_distribution mu
    |> of_or_error
    |> map_unsolvable ~f:(Fn.const InstantiationNotPossible)
  in
  let x_annotated : annotated_identifier =
    {
      id = x;
      idx = None;
      tau =
        {
          var_type = TBasic (output_type_of_distribution mu);
          qualifier = VarConditioning;
        };
    }
  in
  let replace_goal v : goal =
    {
      lambda = new_lambda;
      gamma =
        (* Adds the constraint that mu(v) != 0 *)
        {
          expr =
            Binop
              ( NotEqual,
                { expr = ValR 0.; tau = TReal },
                { expr = ProbOf (mu, v); tau = TReal } );
          tau = TBoolean;
        }
        :: List.map state.gamma ~f:(fun e ->
            replace_var_expr x_annotated v e |> Or_error.ok_exn);
      p = replace_var x_annotated v state.p |> Or_error.ok_exn;
      q = replace_var x_annotated v state.q |> Or_error.ok_exn;
    }
  in
  List.map (all_support x_domain) ~f:replace_goal |> return

(** Instantiate the first conditioning on a domain of a given max size. *)
let instantiate_conditioning_max_size (state : goal) : goal list step_output =
  let size = (Local_config.get ()).instantiation_max_size in
  let%bind x, mu =
    List.find_map state.lambda ~f:(fun qi ->
        match qi with
        | QIConditioning (x, mu) ->
            support_of_finite_distribution mu
            |> Result.ok
            |> Option.bind ~f:(fun supp ->
                if size_support supp <= size then Some (x, mu) else None)
        | _ -> None)
    |> of_option ~error:InstantiationNotPossible
  in
  instantiate_conditioning_var x mu state
