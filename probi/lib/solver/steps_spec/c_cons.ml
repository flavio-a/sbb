open Ir.Types
open Ir.Freevars
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

let some_intersection ~(equal : 'a -> 'a -> bool) (xs : 'a list) (ys : 'a list)
    : bool =
  List.exists xs ~f:(fun x -> List.exists ys ~f:(equal x))

let expr_common = some_intersection ~equal:equal_typed_expr

(** C-CONS: from [C eta -> v . P'] and [C etaq -> vq . Q'] at the top of P and
    Q, to [P' ⊢ Q'] under a conditioning [v] in Λ.

    Without [binder], the two conditionings must be on the same distribution and
    [vq] simply becomes [v]. This is the syntactic rule the normalizing steps
    apply (with [only_invertible], which also asks for a partition expression
    the two share).

    With [~binder:r], the caller has *matched* Q's expression through P's
    conditioning and found it equal to [r], an expression over [v], inside [P']
    (see {!Solver.Match_distributions.distr_match}). The binders are then
    related by [vq = r], not by renaming: [vq] is kept as a fresh universal [w],
    quantified after [v], and [[w = r]] is added to Γ -- read
    [Λ, C v <- eta, ∀ w ▹ Γ, [w = r]; P' ⊢ Q'], ie. [P' ⊢ Q'[w := r]], which the
    normalizing [As_rewrite] performs on the next round. The distributions are
    not compared: [etaq] is [eta] when [r] is invertible in [v] on a uniform
    [eta] (UNIF-TRANS, applied on the goal's side), and [eta >>= r] when [r] is
    injective (a push-forward, which then shows up as a [Bind]). That is what
    makes skipping the check sound, and it is the caller's to guarantee -- the
    rule trusts the match, it does not re-check.

    [w] is universal and not a conditioning variable because [As_rewrite]
    refuses to rewrite a conditioning variable; for the same reason
    [VarConditioning] is at the least-definable end of {!Ir.Types.var_qualifier}
    so that [normalize_equalities] orients [[w = v]] as [w := v] -- see the
    comment there. *)
let c_cons_inner ?(binder : typed_expr option) ~(only_invertible : bool)
    ({ prog_vars; lambda; gamma; p; q } : goal) : goal option =
  (* Check that both p and q are conditioning at top level *)
  let%bind ({ eta; v; p = p' } as p_cond) = is_conditioning p in
  let%bind ({ eta = etaq; v = vq; p = q' } as q_cond) = is_conditioning q in
  (* If "only_invertible" looks for an expression in the intersection *)
  let%bind () =
    Option.some_if
      (if only_invertible then
         expr_common (partition_exprs p_cond) (partition_exprs q_cond)
       else true)
      ()
  in
  let tau_v : annotated_var_type =
    {
      var_type = TBasic (output_type_of_distribution eta);
      qualifier = VarConditioning;
    }
  in
  let v_annotated = { id = v; tau = tau_v; idx = None } in
  match binder with
  | None ->
      (* Same distribution, so Q's binder is P's *)
      let%bind () = Option.some_if (equal_distribution eta etaq) () in
      let lambda' = lambda @ [ QIConditioning (v, eta) ] in
      return
        {
          prog_vars;
          lambda = lambda';
          gamma;
          p = p';
          q = rename_variable vq v_annotated q';
        }
  | Some r ->
      (* Fresh w.r.t. P' too: an input may well use the same binder name on
         both sides, and c_unit_r's is only fresh w.r.t. Q and Λ *)
      let taken =
        union_list
          [
            fv p';
            fv q';
            singleton v;
            of_list (List.map lambda ~f:to_identifier);
            of_list (List.map prog_vars ~f:fst);
          ]
      in
      let w = fresh_name ~prefix:vq taken in
      let tau_w = output_type_of_distribution etaq in
      let w_annotated =
        {
          id = w;
          idx = None;
          tau = { var_type = TBasic tau_w; qualifier = VarUniversal };
        }
      in
      let w_expr = { expr = Id w_annotated; tau = tau_w } in
      let w_eq_r =
        { expr = Binop (Equal, w_expr, r); tau = TBoolean }
        |> normalize_equalities
      in
      let lambda' =
        lambda @ [ QIConditioning (v, eta); QIUniversal (w, TBasic tau_w) ]
      in
      return
        {
          prog_vars;
          lambda = lambda';
          gamma = w_eq_r :: gamma;
          p = p';
          q = rename_variable vq w_annotated q';
        }

(** C-CONS as a normalizing step.

    The first parameter decides whether it looks for the same expression in P
    and Q *)
let c_cons ~(only_invertible : bool) =
  fire_of_partial ~f:(c_cons_inner ~only_invertible)
