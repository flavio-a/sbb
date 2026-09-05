open Ir.Types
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

(** How Q's conditioning variable is expressed in terms of P's, when the two
    conditionings can be lined up at all.

    [Same] is the ordinary case: identical distributions, so Q's binder simply
    becomes P's. [PushedForward f] is Q conditioning on a push-forward of what P
    conditions on, so Q's binder is [f] of P's. *)
type binder_relation =
  | Same
  | PushedForward of Ir.Expr_gen.pure_expr * identifier

(** Relates P's conditioning distribution to Q's, or [None] if it cannot.

    Beyond the identical case, accepts a Q that conditions on [Bind (x, eta, f)]
    -- the push-forward of P's own [eta] along [f], which is what
    {!Solver.Match_push_forward} produces when it matches a goal's conditioning
    against P's. Sound only when [f] is injective: the fibre of the pushed
    distribution over an outcome is a *mixture* of the states P's conditioning
    decomposes into, and [*] is not closed under mixtures, so a fibre has to be
    a singleton. [ctx] is the permission to check that, and its absence is the
    permission to skip the whole case -- which is how the normalizing use of
    this rule stays a pure syntactic step. *)
let relate_binders ?(pushforward_ctx : Z3.context option) (eta : distribution)
    (etaq : distribution) : binder_relation option =
  if equal_distribution eta etaq then return Same
  else
    let%bind ctx = pushforward_ctx in
    match etaq with
    | Bind (x, eta', f) when equal_distribution eta eta' ->
        let f_expr = typed_expr_of_pure f in
        let y_vec =
          fv_annotated_expr f_expr
          |> List.filter ~f:(fun y -> not (equal_identifier x y.id))
        in
        let x_annotated =
          {
            id = x;
            idx = None;
            tau =
              {
                var_type = TBasic (output_type_of_distribution eta);
                qualifier = VarBind;
              };
          }
        in
        Option.some_if
          (Smtencoding.Invert_functions.is_injective ctx f_expr y_vec
             x_annotated)
          (PushedForward (f, x))
    | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
    | IndepProd _ | Marginal _ | Bind _ | Id _ ->
        None

let c_cons_inner ?(pushforward_ctx : Z3.context option)
    ~(only_invertible : bool) ({ prog_vars; lambda; gamma; p; q } : goal) :
    goal option =
  (* Check that both p and q are conditioning with the same eta at top level *)
  let%bind { eta; v; p = p'; exprs = exprsp } = is_conditioning p in
  let%bind { eta = etaq; v = vq; p = q'; exprs = exprsq } = is_conditioning q in
  (* Check the two distributions line up *)
  let%bind relation = relate_binders ?pushforward_ctx eta etaq in
  (* If "only_invertible" looks for an expression in the intersection *)
  let%bind _ =
    Option.some_if ((not only_invertible) || expr_common exprsp exprsq) ()
  in
  (* Apply the rule *)
  let tau_v : annotated_var_type =
    {
      var_type = TBasic (output_type_of_distribution eta);
      qualifier = VarConditioning;
    }
  in
  let v_annotated = { id = v; tau = tau_v; idx = None } in
  let%bind q'' =
    match relation with
    | Same -> return (rename_variable vq v_annotated q')
    | PushedForward (f, x) ->
        (* Q's binder is f of P's, so substitute rather than rename. The body
           is written in terms of its own binder x, which becomes P's v. *)
        let f_of_v = typed_expr_of_pure f |> rename_var_expr x v_annotated in
        (* vq ranges over the *pushed-forward* distribution's output, which is
           f's type, not eta's. *)
        let vq_annotated =
          {
            id = vq;
            idx = None;
            tau =
              {
                var_type = TBasic (output_type_of_distribution etaq);
                qualifier = VarConditioning;
              };
          }
        in
        subst_var vq_annotated f_of_v q' |> Result.ok
  in
  let lambda' = lambda @ [ QIConditioning (v, eta) ] in
  return { prog_vars; lambda = lambda'; gamma; p = p'; q = q'' }

(** C-CONS.

    The first parameter decides whether it looks for the same expression in P
    and Q *)
let c_cons ~(only_invertible : bool) =
  fire_of_partial ~f:(c_cons_inner ~only_invertible)
