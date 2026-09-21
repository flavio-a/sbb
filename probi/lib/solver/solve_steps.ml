(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open Unifiers
open State_t
open Match_distributions
open Step_output_monad
open Step_output_monad.S.Let_syntax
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
    p =
      Sure ({ expr = Binop (Equal, v_expr, e); tau = TBoolean } |> simplify_expr)
      |> aoat;
  }

let c_frame ({ eta; v; p } : decorated_conditioning) (ps : assertion list) :
    assertion =
  Conditioning { eta; v; p = Star (p :: ps) |> aoat |> simplify_and_star }
  |> aoat

type step_inner_param = {
  prog_vars : var_type definitions;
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

(* C-UNIT-R and C-FRAME in P, then C-CONS *)
let conditioning_helper_p prog_vars lambda gamma' q' (v : string) p_match ps' :
    goal step_stmonad =
  (* C-UNIT-R if p_match is Dist: mu in P and eta in Q are equal after the
     unifiers, so Q's binder is simply P's. A matched conditioning instead
     says how Q's expression reads over its binder, and C-CONS relates the
     two binders through that. *)
  let p_cond, binder =
    match p_match with
    | DMDist (e, mu) ->
        (* Q's binder [v] is only fresh w.r.t. Q and Λ; here it also becomes
           the binder over [ps'], so it must avoid their free variables and
           the program variables, or a program variable named [v] in [ps']
           would be captured *)
        let taken =
          union_list
            [
              fv q';
              union_list (List.map ps' ~f:fv);
              of_list (List.map ~f:to_identifier lambda);
              of_list (List.map prog_vars ~f:fst);
            ]
        in
        let v' = fresh_name ~prefix:v taken in
        (c_unit_r e mu v', None)
    | DMConditioning (cond, r) -> (cond, Some r)
  in
  (* C-FRAME-L *)
  let p' = c_frame p_cond ps' in
  (* C-CONS. It can refuse on the C-UNIT-R side -- the match established that
     P justifies Q's expression, not that the two conditionings line up -- so
     this fails the goal rather than raising. *)
  Steps_spec.C_cons.c_cons_inner ?binder ~only_invertible:false
    { prog_vars; lambda; gamma = gamma'; p = p'; q = q' }
  |> of_option ~error:QNotStep

(* Applies unifiers, C-UNIT-R in Q, C-FRAME in Q (if possible), C-UNIT-R in P
   and C-FRAME-L in P and finally C-CONS. *)
let conditioning_helper_inner_q prog_vars lambda gamma qs q'_cond idx p p_match
    ps' unifiers : step_inner_output step_stmonad =
  let rest_precise = List.for_alli qs ~f:(fun i q -> i = idx || q.precise) in
  (* applies the unifiers to Q and gamma *)
  let qs' = List.map qs ~f:(apply_unifiers unifiers) in
  let gamma' = List.map gamma ~f:(apply_unifiers_expr unifiers) in
  (* If the rest is precise, C-UNIT-R + C-FRAME + top-level is conditioning *)
  if rest_precise then
    let qs_others = List.filteri qs' ~f:(fun i _ -> i <> idx) in
    let q'_framed = c_frame q'_cond qs_others in
    (* This state will match the conditioning case of make_step_q *)
    (* C-UNIT-R and C-FRAME-L in P, then C-CONS *)
    conditioning_helper_p prog_vars lambda gamma' q'_framed q'_cond.v p_match
      ps'
    >>| fun goal -> SIStop goal
  else (* If rest is not precise, cry and go on *)
    return
      (SIContinue (true, { prog_vars; lambda; gamma = gamma'; p; qs = qs'; idx }))

type distr_match_result = distr_match * assertion list * unifier list
(** What {!Match_distributions.find_matching_distr} answers: the piece of P that
    justifies the goal, the leftover *-conjuncts of P, and the unifiers the
    match needs. *)

(** Applies a match found for the [Dist (e, mu)] *-conjunct at [params.idx].

    Separated from the search below so that a caller who found the match some
    other way builds its goal through exactly this code -- see
    {!Push_forward_step}, which enumerates one match per premise conjunct
    instead of taking the first. *)
let apply_dist_match (params : step_inner_param) (e : typed_expr)
    (mu : distribution) ((p_match, ps', unifiers) : distr_match_result) :
    step_inner_output step_stmonad =
  let { prog_vars; lambda; gamma; p; qs; idx } = params in
  (* Store unifiers in state and unify. *)
  let%bind () = modify_unifiers (fun us -> unifiers @ us) in
  let mu' = apply_unifiers_distr unifiers mu in
  (* Fresh w.r.t. P and the program variables too: the binder may end up
     over the other conjuncts of Q (C-FRAME) and be identified with P's binder
     (C-CONS), so a program variable named [vq] would otherwise be captured *)
  let taken =
    union_list
      [
        fv p;
        union_list (List.map qs ~f:fv);
        of_list (List.map ~f:to_identifier lambda);
        of_list (List.map prog_vars ~f:fst);
      ]
  in
  let v' = fresh_name ~prefix:"vq" taken in
  let q'_cond = c_unit_r e mu' v' in
  conditioning_helper_inner_q prog_vars lambda gamma qs q'_cond idx p p_match
    ps' unifiers

(** Applies a match found for the [Conditioning] *-conjunct at [params.idx]. See
    {!apply_dist_match} for why this is not inlined in the search. *)
let apply_conditioning_match (params : step_inner_param)
    ((p_match, ps', unifiers) : distr_match_result) :
    step_inner_output step_stmonad =
  let { prog_vars; lambda; gamma; p; qs; idx } = params in
  let q' = List.nth_exn qs idx in
  let%bind () = modify_unifiers (fun us -> unifiers @ us) in
  let q'' = apply_unifiers unifiers q' in
  let q'_cond = q'' |> is_conditioning |> Option.value_exn in
  conditioning_helper_inner_q prog_vars lambda gamma qs q'_cond idx p p_match
    ps' unifiers

(** Applies a match found for a whole goal that is a [Dist]: it discharges the
    goal outright, and only the unifiers survive. *)
let apply_top_dist_match (state : goal) ((_, _, unifiers) : distr_match_result)
    : goal step_stmonad =
  let%bind () = modify_unifiers (fun us -> unifiers @ us) in
  return { state with q = pure_true }

(** Applies a match found for a whole goal that is a [Conditioning]: C-UNIT-R
    and C-FRAME-L in P, then C-CONS. *)
let apply_top_conditioning_match (state : goal) (v : identifier)
    ((p_match, ps', unifiers) : distr_match_result) : goal step_stmonad =
  let { prog_vars; lambda; gamma; p = _; q } = state in
  let%bind () = modify_unifiers (fun us -> unifiers @ us) in
  let q' = apply_unifiers unifiers q in
  let gamma' = List.map gamma ~f:(apply_unifiers_expr unifiers) in
  conditioning_helper_p prog_vars lambda gamma' q' v p_match ps'

(** Makes a step on the selected element of a *-conjunct.

    [push_forward] says whether the distribution search may match through a
    function (see {!Match_distributions.find_matching_distr}). It is a parameter
    rather than a read of [Local_config] so that the backtracking wiring can
    reuse this code with the rule forced on. *)
let make_step_q_inner ~(push_forward : bool) (ctx : Z3.context)
    (params : step_inner_param) : step_inner_output step_stmonad =
  let { prog_vars; lambda; gamma; p; qs; idx } = params in
  let q' = List.nth_exn qs idx in
  (* Helper: replace element at idx in qs with q_new *)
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
          (SIContinue
             ( true,
               { prog_vars; lambda; gamma; p; qs = replace_at qs q_out; idx } ))
  | Dist (e, mu) -> (
      (* Tries to find a matching distribution *)
      match
        find_matching_distr ~push_forward ~allow_own_var_change:true ctx lambda
          gamma p e mu
      with
      | None ->
          (* Not found: goes on *)
          return (SIContinue (false, params))
      | Some found -> apply_dist_match params e mu found)
  | Conditioning ({ eta; v = _; p = p' } as cond) -> (
      (* Q' is a conditioning: looks for a matching distribution in P *)
      match
        List.find_map (partition_exprs cond) ~f:(fun e ->
            find_matching_distr ~push_forward ~allow_own_var_change:p'.precise
              ctx lambda gamma p e eta)
      with
      | None ->
          (* Not found: goes on *)
          return (SIContinue (false, params))
      | Some found -> apply_conditioning_match params found)
  | Exist _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on an \
         exist (preprocess the assertion first)"
  | Star _ ->
      failwith
        "this shouldn't happen, make_step_q_inner should never be called on a \
         star (normalize the assertion first)"

(** Output is either a new goal (some progress was made) or a reason for the
    failure of the goal resolution. *)
let make_all_steps_q_inner ~(push_forward : bool) (ctx : Z3.context)
    (params : step_inner_param) : goal step_stmonad =
  let n = List.length params.qs in
  let rec go (progress : bool) (params : step_inner_param) :
      (bool * goal) step_stmonad =
    match%bind make_step_q_inner ~push_forward ctx params with
    | SIStop state -> return (true, state)
    | SIContinue (made_progress, { prog_vars; lambda; gamma; p; qs; idx }) ->
        let progress' = progress || made_progress in
        if idx + 1 >= n then
          return
            (progress', { prog_vars; lambda; gamma; p; q = Star qs |> aoat })
        else go progress' { prog_vars; lambda; gamma; p; qs; idx = idx + 1 }
  in
  let%bind progress, new_state = go false params in
  if progress then return new_state else fail QNotStep

(** The joint push-forward as a match for a whole goal [e ~ mu], in the shape
    {!Match_distributions.find_matching_distr} answers: a [DMDist] at the
    distribution the target follows, the frame, and the unifiers -- checked
    against Λ as every match is. Off under [--push-forward off]: it is a
    push-forward, and that mode documents the behaviour before the rule existed.

    Only for a goal that is exactly one [Dist]. The rule is the most permissive
    of all -- it justifies nearly any target whose variables are owned -- and
    consumes several leaves at once; on a *-conjunct it would have to be offered
    as backtrackable alternatives like {!Push_forward_step}. For a single [Dist]
    there is no rest of the proof to take resources from, so committing to it is
    fine. *)
let joint_push_forward_match (ctx : Z3.context)
    (lambda : quantified_identifier list) (p : assertion) (e : typed_expr)
    (mu : distribution) : distr_match_result option =
  let open Option.Let_syntax in
  match (Local_config.get ()).push_forward with
  | PFOff -> None
  | PFInline | PFBacktracking ->
      let%bind mu_e, rest =
        Match_joint_push_forward.joint_push_forward ctx p e
      in
      let%bind unifiers = unify_distrs mu_e mu in
      checks_all_unifiers_deps lambda (DMDist (e, mu_e), rest, unifiers)

(** Expects state to be normalized.

    Output is either a new goal (some progress was made) or a reason for the
    failure of the goal resolution. *)
let make_step_q ~(push_forward : bool) (ctx : Z3.context) (state : goal) :
    goal step_stmonad =
  let { prog_vars; lambda; gamma; p; q } = state in
  let p = simplify_and_star p in
  let q = lift_exists_bunch (simplify_and_star q) in
  let state = { prog_vars; lambda; gamma; p; q } in
  match q.p with
  | Pure _ | Sure _ -> fail QNotStep
  | Dist (e, mu) -> (
      (* Tries to find a matching distribution: if found, the goal is solved.
         The joint push-forward last, once the ordinary search has nothing: see
         [joint_push_forward_match]. *)
      match
        Option_utils.first_some_thunk
          (find_matching_distr ~push_forward ~allow_own_var_change:true ctx
             lambda gamma p e mu) (fun () ->
            joint_push_forward_match ctx lambda p e mu)
      with
      | Some found -> apply_top_dist_match state found
      | None -> fail QNotStep)
  | Relational _ -> fail RelationalNotImplemented
  | And _ ->
      (* Tries to merge ands of distributions *)
      let new_q = merge_and_dist q in
      if is_and new_q |> Option.is_some then fail AndUnsolvable
      else return { prog_vars; lambda; gamma; p; q = new_q }
  | Exist (x, tau_x, q') ->
      (* Rename x to be fresh *)
      let fvs =
        union
          (of_list (List.map prog_vars ~f:fst))
          (of_list (List.map lambda ~f:to_identifier))
      in
      let x' = fresh_name ~prefix:x fvs in
      let q' = alpha_rename x x' q' in
      let new_lambda = lambda @ [ QIExistential (x', tau_x) ] in
      return { prog_vars; lambda = new_lambda; gamma; p; q = q' }
  | Conditioning ({ eta; v; p = q' } as cond) -> (
      (* Q is a conditioning: looks for a matching distribution in P and applies C-CONS *)
      match
        List.find_map (partition_exprs cond) ~f:(fun e ->
            find_matching_distr ~push_forward ~allow_own_var_change:q'.precise
              ctx lambda gamma p e eta)
      with
      | Some found -> apply_top_conditioning_match state v found
      (* Fallback to SMT *)
      | None -> fail QNotStep)
  | Star qs ->
      make_all_steps_q_inner ~push_forward ctx
        { prog_vars; lambda; gamma; p; qs; idx = 0 }

(* ========================================================================== *)

(* Split the list on the first element that satisfies the predicate. That element is the head of the second list *)
let split_first ~(p : 'a -> bool) (xs : 'a list) : 'a list * 'a list =
  let pre, post =
    List.map xs ~f:(fun x -> (x, p x))
    |> List.split_while ~f:(fun (_, px) -> not px)
  in
  (List.map ~f:fst pre, List.map ~f:fst post)

(** Inserts [qi] immediately before [anchor] in [lambda]; [None] if [anchor] is
    not there. *)
let insert_before (lambda : quantified_identifier list) (anchor : identifier)
    (qi : quantified_identifier) : quantified_identifier list option =
  match
    List.split_while lambda ~f:(fun qi' ->
        not (equal_identifier (to_identifier qi') anchor))
  with
  | _, [] -> None
  | before, after -> Some (before @ (qi :: after))

(** Brings [above_x] up to date with the evars a branch introduced above [x]:
    each [introduced] whose anchor is in [above_x] is spliced in before that
    anchor. Returns the extended [above_x] and the entries that went in, newest
    first like the input.

    Only those. An evar anchored below [x] -- or to something the branch itself
    appended at the end of its [Λ], such as a [Q]-side existential -- may be
    bound differently per branch, exactly like the rest of [below_x], so the
    later branches need not know it. And the anchor being above [x] is what
    makes the introduced evar above [x] as well: the step put it before its
    anchor. *)
let splice_introduced (above_x : quantified_identifier list)
    (introduced : introduced_evar list) :
    quantified_identifier list * introduced_evar list =
  (* Walked oldest first, so that an evar anchored to an evar introduced
     earlier in the same branch finds its anchor already spliced in. *)
  List.fold (List.rev introduced) ~init:(above_x, [])
    ~f:(fun (above_x, spliced) ({ qi; anchor } as ev) ->
      match insert_before above_x anchor qi with
      | None -> (above_x, spliced)
      | Some above_x' -> (above_x', ev :: spliced))

(** Instantiate a conditioning variable in Λ, transforming the goal in a list of
    goals, then solve them all using the provided strategy.

    To make this sound in the presence of existential variables, every
    unification of existential variables that appeared above x is forced to all
    subsequent goals in the instantiation. If all goals solve with the same
    unifications for evars, then the unifications can be lifted above the
    instantiation and everything is sound.

    "Appeared above x" is judged against a [Λ] snapshot taken before any branch
    runs, and a branch can add evars above [x] of its own (the indep-split does:
    [?µ := ?µ1 ⊗ ?µ2] with [?µ1], [?µ2] inserted before [?µ]). Those are above
    [x] too, so their bindings must be forced as well -- but they are not in the
    snapshot, so on its own the snapshot would force [?µ]'s unifier and let the
    other branches re-bind [?µ1], [?µ2] at will. Hence each branch reports what
    it introduced ({!Step_output_monad.introduced_evar}) and the snapshot is
    extended with it before the next branch runs. *)
let instantiate_conditioning_var ~(strategy : goal -> unit step_stmonad)
    (x : identifier) (mu : distribution) (state : goal) : unit step_stmonad =
  (* Splits lambda on conditioned variable x *)
  let above_x0, below_x =
    split_first state.lambda ~p:(fun qi ->
        match qi with
        | QIConditioning (y, _) -> equal_identifier x y
        | _ -> false)
  in
  (* Removes x from lambda (if there is no x, fails) *)
  let%bind below_x =
    List.tl below_x |> of_option ~error:InstantiationNotPossible
  in
  (* Get the domain of x (if it can't, fails) *)
  let%bind x_domain =
    support_of_finite_distribution mu
    |> of_or_error
    |> map_unsolvable ~f:(Fn.const InstantiationNotPossible)
  in
  (* annotated_identifier for x *)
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
  (* Gets the initial info; it is hidden from the branches (each starts from
     [default_step_info]) so that what a branch reports through [get] is that
     branch's own doing. *)
  let%bind info0 = get in
  (* Goes through the goals 1 by 1, keeping a list of "active" unifiers and
     the Λ above x. Active unifiers are the unifiers that were found during
     this conditioning for evars above x. Initially there is no active
     unifier. Before solving a goal, the active unifiers are applied. Every
     time the resolution of a goal produces some new unifiers, they are added
     to the list of active unifiers; and every time it introduces evars above
     x, the Λ above x grows by them, so that the next goals quantify them and
     unifiers binding them are recognised as above x. In the end, restore the
     initial info0 together with all the active unifiers and the introduced
     evars that went above x (by definition, what the resolution of the goal
     through instantiation contributed). *)
  let replace_goal above_x unifiers v : goal =
    let lambda = above_x @ below_x in
    let p =
      replace_var x_annotated v state.p
      |> Or_error.ok_exn
      |> apply_unifiers_recorded unifiers
    in
    let q =
      replace_var x_annotated v state.q
      |> Or_error.ok_exn
      |> apply_unifiers_recorded unifiers
    in
    let gamma =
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
          replace_var_expr x_annotated v e
          |> Or_error.ok_exn
          |> apply_unifiers_recorded_expr unifiers)
    in
    { prog_vars = state.prog_vars; lambda; gamma; p; q }
  in
  (* Goals are obtained by replacing x with a value from the domain *)
  let%bind _, active_unifiers, active_introduced =
    fold_step_output (all_support x_domain) ~init:(above_x0, [], [])
      ~f:(fun (above_x, active_unifiers, active_introduced) v ->
        let state' = replace_goal above_x active_unifiers v in
        let%bind () = put default_step_info in
        let%bind () = strategy state' in
        let%bind { unifiers; introduced } = get in
        (* First what the branch put above x, so that a unifier binding one of
           those counts as above x just below *)
        let above_x, spliced = splice_introduced above_x introduced in
        (* Only keep unifiers for variables above x, variables below x can be
           unified differently in different cases *)
        let new_active_u =
          List.filter unifiers ~f:(fun u ->
              let u_id = evar_of_unifier u in
              List.exists above_x ~f:(fun qi ->
                  equal_identifier u_id (to_identifier qi)))
        in
        return
          (above_x, new_active_u @ active_unifiers, spliced @ active_introduced))
  in
  (* Newest first, as everywhere in [step_info] *)
  put
    {
      unifiers = active_unifiers @ info0.unifiers;
      introduced = active_introduced @ info0.introduced;
    }

(** Instantiate the first conditioning on a domain of a given max size. *)
let instantiate_conditioning_max_size ~(strategy : goal -> unit step_stmonad)
    (state : goal) : unit step_stmonad =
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
  instantiate_conditioning_var ~strategy x mu state
