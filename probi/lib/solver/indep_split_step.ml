(** Instantiating a pair-typed distribution evar to an [IndepProd], as a set of
    alternatives to backtrack over.

    See the [.mli] for what this is for and why it cannot be a normalizing step.
*)

open Ir.Types
open Ir.Freevars
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Ir.Transformations
open State_t
open Match_distributions
open Unifiers
open Step_output_monad
open Step_output_monad.S.Let_syntax
open Base

type guard = Z3.context -> goal -> typed_expr -> bool

(** Builds [fst e] / [snd e], simplified so a literal pair collapses back to its
    component. The same projection the rewrite in
    {!Ir.Transformations.split_indep_prod} will build. *)
let proj (e : typed_expr) (op : expr_un_op) (tau : basic_var_type) : typed_expr
    =
  { expr = Unop (op, e); tau } |> simplify_expr

(** A fresh distribution evar over [tau], avoiding [avoid]. *)
let fresh_distr_evar ~(prefix : string) (avoid : var_set) (tau : basic_var_type)
    : identifier * distribution =
  let id = fresh_name ~prefix avoid in
  ( id,
    Id
      {
        id;
        idx = None;
        tau = { var_type = TDistribution tau; qualifier = VarExistential };
      } )

(** Whether the ordinary distribution search can be expected to justify [target]
    eventually: either it matches it now, or [target] is pair-typed and will be
    split in its turn into halves it can match.

    The recursion is not optional. The search has no rule for a pair target at
    all, so without it every nested pair would be refused. It terminates on the
    pair-nesting depth of [target.tau].

    Run without the push-forward rule, to keep the guard cheap and out of
    [invert_functions_timeout] twice per candidate. UNIF-TRANS still applies,
    which is what a half like [¬d] needs. *)
let will_match (ctx : Z3.context) ({ lambda; gamma; p; _ } : goal)
    (e : typed_expr) : typed_expr -> bool =
  (* A constant name rather than a counter draw: the probe's binding is read
     for nothing but whether it exists, and drawing here would move the global
     counter on every candidate the guard merely looks at. *)
  let name_prefix = "#mu_guard" in
  let taken = union (fv_expr e) (fv p) in
  let name =
    if mem taken name_prefix then fresh_name ~prefix:name_prefix taken
    else name_prefix
  in
  let matches (target : typed_expr) : bool =
    let probe_mu =
      Id
        {
          id = name;
          idx = None;
          tau =
            { var_type = TDistribution target.tau; qualifier = VarExistential };
        }
    in
    find_matching_distr ~push_forward:false ~match_precise:true ctx lambda gamma
      p target probe_mu
    |> Option.is_some
  in
  let rec go (target : typed_expr) : bool =
    matches target
    ||
    match is_pair_type target.tau with
    | None -> false
    | Some (t1, t2) -> go (proj target First t1) && go (proj target Second t2)
  in
  go

(** Applies [combine] to the two projections of a pair-typed [e]. [combine]
    takes the second as a thunk, so a guard that has already decided does not
    pay for the second half's invertibility queries. *)
let guard_of ~(combine : bool -> (unit -> bool) -> bool) : guard =
 fun ctx state e ->
  match is_pair_type e.tau with
  | None -> false
  | Some (tau1, tau2) ->
      let wm = will_match ctx state e in
      combine (wm (proj e First tau1)) (fun () -> wm (proj e Second tau2))

(** See the [.mli] for documentation. *)
let guard_both : guard = guard_of ~combine:(fun a b -> a && b ())

(** See the [.mli] for documentation. *)
let guard_either : guard = guard_of ~combine:(fun a b -> a || b ())

(** Whether [x] is quantified as an existential in [lambda] -- the precondition
    of {!insert_evars_before}, checked separately so a candidate can be declined
    before anything about it is built. *)
let is_quantified_evar (lambda : quantified_identifier list) (x : identifier) :
    bool =
  List.exists lambda ~f:(fun qi ->
      equal_identifier (to_identifier qi) x && is_existential_qi qi)

(** Inserts [new_qis] immediately before [x] in [lambda], keeping [x] where it
    is. [None] if [x] is not there as an existential.

    Before, not after: {!Unifiers.checks_unifier_deps} rejects a unifier that
    depends on a variable quantified after the evar it binds, so
    [?µ := ?µ1 ⊗ ?µ2] is only admissible with the halves quantified earlier.
    Mildly over-restrictive -- a half that later wants to depend on something
    between them is refused -- and accepted as such.

    [x] is left in place even though the unifier now determines it. Nothing
    depends on that: {!Solve_steps.instantiate_conditioning_var} decides which
    unifiers to force across instantiation branches from the [Λ] it snapshots
    before any branch runs, not from the branch's own [Λ], and
    [Remove_variables] drops [x] at the next normalization anyway. It is simply
    not this function's job.

    The insertion itself, though, that instantiation must hear about, since its
    snapshot predates it: see {!apply_split}. *)
let insert_evars_before (lambda : quantified_identifier list) (x : identifier)
    (new_qis : quantified_identifier list) : quantified_identifier list option =
  let rec go (acc : quantified_identifier list)
      (rest : quantified_identifier list) =
    match rest with
    | [] -> None
    | qi :: _ when equal_identifier (to_identifier qi) x ->
        if is_existential_qi qi then Some (List.rev acc @ new_qis @ rest)
        else None
    | qi :: rest -> go (qi :: acc) rest
  in
  go [] lambda

(** Records [unifiers] and [introduced], and applies the unifiers to Q and Γ --
    not to P: the evar is a goal-side one, and this is what
    {!Solve_steps.conditioning_helper_inner_q} touches when it applies the
    unifiers a match produced.

    [introduced] is recorded for the sake of any conditioning instantiation this
    step runs inside: that instantiation forces the unifier [?µ := ?µ1 ⊗ ?µ2]
    onto its other branches, and their [Λ] must then contain [?µ1], [?µ2] for
    the bindings of those to be forced too. See
    {!Step_output_monad.introduced_evar}. *)
let apply_split (state : goal) (lambda : quantified_identifier list)
    (introduced : introduced_evar list) (unifiers : unifier list) :
    goal step_stmonad =
  let%bind () = modify_unifiers (fun us -> unifiers @ us) in
  let%bind () = record_introduced introduced in
  return
    {
      state with
      lambda;
      gamma = List.map state.gamma ~f:(apply_unifiers_expr unifiers);
      q = apply_unifiers unifiers state.q;
    }

(** The candidate for one goal [e ~ Id x], or [None] if it does not apply. *)
let candidate_of_dist ~(guard : guard) (ctx : Z3.context) (state : goal)
    (e : typed_expr) (mu : distribution) : goal step_stmonad option =
  let open Option.Let_syntax in
  let { lambda; q; _ } = state in
  let%bind x = match mu with Id x -> Some x | _ -> None in
  let%bind () = Option.some_if (is_existential_variable x) () in
  let%bind tau1, tau2 = is_pair_type e.tau in
  (* Everything that can decline comes before the two draws below, so that a
     candidate the search never sees does not move the global fresh-name
     counter. *)
  let%bind () = Option.some_if (is_quantified_evar lambda x.id) () in
  let%bind () = Option.some_if (guard ctx state e) () in
  let avoid = union (fv q) (of_list (List.map lambda ~f:to_identifier)) in
  let id1, mu1 = fresh_distr_evar ~prefix:"!mu_split" avoid tau1 in
  let id2, mu2 = fresh_distr_evar ~prefix:"!mu_split" avoid tau2 in
  let new_qis =
    [
      QIExistential (id1, TDistribution tau1);
      QIExistential (id2, TDistribution tau2);
    ]
  in
  let%bind lambda' = insert_evars_before lambda x.id new_qis in
  let introduced = List.map new_qis ~f:(fun qi -> { qi; anchor = x.id }) in
  return
    (apply_split state lambda' introduced [ UEDistr (x, IndepProd (mu1, mu2)) ])

(** See the [.mli] for documentation. *)
let make_step_q_alternatives ?(guard : guard = guard_both) (ctx : Z3.context)
    (state : goal) : goal step_stmonad list =
  let { prog_vars; lambda; gamma; p; q } = state in
  let p = simplify_and_star p in
  let q = lift_exists_bunch (simplify_and_star q) in
  let state = { prog_vars; lambda; gamma; p; q } in
  let of_dist (q' : assertion) : goal step_stmonad list =
    match q'.p with
    | Dist (e, mu) -> candidate_of_dist ~guard ctx state e mu |> Option.to_list
    | Pure _ | Sure _ | Relational _ | And _ | Exist _ | Conditioning _ | Star _
      ->
        []
  in
  match q.p with
  | Star qs -> List.concat_map qs ~f:of_dist
  | Dist _ -> of_dist q
  | Pure _ | Sure _ | Relational _ | And _ | Exist _ | Conditioning _ -> []
