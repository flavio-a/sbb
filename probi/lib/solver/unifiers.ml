open Ir.Types
open Ir.Program_states
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open State_t
open Base
open Base.Option.Let_syntax

(** A description of how to unify an existential variable *)
type unifier =
  | UEDistr of annotated_identifier * distribution
  | UEBasicV of annotated_identifier * value
  | UEBasicI of annotated_identifier * annotated_identifier
[@@deriving eq]

let evar_of_unifier (u : unifier) : identifier =
  match u with UEDistr (id, _) | UEBasicV (id, _) | UEBasicI (id, _) -> id.id

let apply_unifier (q : assertion) (unifier : unifier) : assertion =
  match unifier with
  | UEDistr (x, mu) -> replace_distr x mu q |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var x v q |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_variable x.id y q

let apply_unifiers (unifiers : unifier list) (q : assertion) : assertion =
  List.fold unifiers ~init:q ~f:apply_unifier

let apply_unifier_expr (e : typed_expr) (unifier : unifier) : typed_expr =
  match unifier with
  | UEDistr (x, mu) -> replace_distr_expr x mu e |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var_expr x v e |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_var_expr x.id y e

let apply_unifiers_expr (unifiers : unifier list) (e : typed_expr) : typed_expr
    =
  List.fold unifiers ~init:e ~f:apply_unifier_expr

let apply_unifier_distr (eta : distribution) (unifier : unifier) : distribution
    =
  match unifier with
  | UEDistr (x, mu) -> replace_distr_distribution x mu eta |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var_distribution x v eta |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_var_distribution x.id y eta

let apply_unifiers_distr (unifiers : unifier list) (eta : distribution) :
    distribution =
  List.fold unifiers ~init:eta ~f:apply_unifier_distr

(** Applies a newest-first list of recorded unifiers to a goal that has seen
    none of them: oldest first, so that an evar a unifier introduces on its
    right-hand side is then bound by the later unifier that binds it. *)
let apply_unifiers_recorded (unifiers : unifier list) (q : assertion) :
    assertion =
  apply_unifiers (List.rev unifiers) q

let apply_unifiers_recorded_expr (unifiers : unifier list) (e : typed_expr) :
    typed_expr =
  apply_unifiers_expr (List.rev unifiers) e

(** Check that a unifier doesn't depend on variables defined below the
    existential variable it's unifying. *)
let checks_unifier_deps (lambda : quantified_identifier list) (u : unifier) :
    bool =
  let u_id, u_deps =
    match u with
    | UEDistr (id, mu) -> (id.id, fv_distribution mu)
    | UEBasicV (id, _) -> (id.id, empty)
    | UEBasicI (id, id') -> (id.id, singleton id'.id)
  in
  lambda |> List.map ~f:to_identifier
  (* Variables defined below u_id in lambda *)
  |> List.drop_while ~f:(Fn.non (equal_identifier u_id))
  (* None them is in the dependencies of u *)
  |> List.for_all ~f:(Fn.non (mem u_deps))

let checks_all_unifiers_deps (lambda : quantified_identifier list)
    (v : 'a * 'b * unifier list) : ('a * 'b * unifier list) option =
  let _, _, unifiers = v in
  Option.some_if (List.for_all unifiers ~f:(checks_unifier_deps lambda)) v

(* ======================== Distribution unification ======================== *)

(** Unify mu2 into mu1 under the assumption that mu1 has no evars.

    Return a list of unifiers. A unifier is a substitution for an evar.

    There's a bunch of approximations, made because they are currently hard to
    encode. For instance:
    - if mu2 is not a variable and mu1 is a variable, they never unify (this is
      actually possible but currently hard to encode)
    - if mu2 is a universal/conditioning variable, only unify with something
      directly equal (again, hard to encode) *)
let unify_distrs (mu1 : distribution) (mu2 : distribution) : unifier list option
    =
  if not (List.is_empty (get_distr_evars mu1)) then
    failwith "shouldn't call unify_distrs with a mu1 containing evars"
  else
    let rec go (mu1 : distribution) mu2 : unifier list option =
      match mu2 with
      | BernoulliF p2 -> (
          match mu1 with
          | BernoulliF p1 -> Option.some_if (Float.equal p1 p2) []
          | DeltaV (BooleanV b) ->
              Option.some_if (Float.equal p2 (if b then 1.0 else 0.0)) []
          | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _
          | Marginal _ | Bind _ | Id _ ->
              None)
      | BernoulliI x2 -> (
          if is_existential_variable x2 then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | BernoulliF p1 -> [ UEBasicV (x2, RealV p1) ] |> return
            | BernoulliI x1 -> [ UEBasicI (x2, x1) ] |> return
            | DeltaV (BooleanV b) ->
                [ UEBasicV (x2, RealV (if b then 1.0 else 0.0)) ] |> return
            | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _ | Marginal _
            | Bind _ ->
                None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | BernoulliI x1 ->
                Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Bind _ | Id _ ->
                None)
      | Uniform n2 -> (
          match mu1 with
          | Uniform n1 -> Option.some_if (equal_int_bound n1 n2) []
          | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
          | Marginal _ | Bind _ ->
              None
          | Id _ -> None)
      | DeltaV v2 -> (
          match mu1 with
          | BernoulliF p1 -> (
              match v2 with
              | BooleanV b ->
                  Option.some_if (Float.equal p1 (if b then 1.0 else 0.0)) []
              | IntegerV _ | RealV _ | PairV (_, _) -> None)
          | DeltaV v1 -> Option.some_if (equal_value v1 v2) []
          | DeltaI _ (* TODO *) | Uniform _ (* TODO *) | IndepProd _ (* TODO *)
          | BernoulliI _ | Marginal _ | Bind _ | Id _ ->
              None)
      | DeltaI x2 -> (
          if is_existential_variable x2 then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | DeltaV v -> [ UEBasicV (x2, v) ] |> return
            | DeltaI x1 -> [ UEBasicI (x2, x1) ] |> return
            | BernoulliF _ | BernoulliI _ -> None (* TODO *)
            | Uniform _ | IndepProd _ | Marginal _ | Bind _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | DeltaI x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | IndepProd _
            | Marginal _ | Bind _ | Id _ ->
                None)
      | IndepProd (mu21, mu22) -> (
          match mu1 with
          | IndepProd (mu11, mu12) ->
              let%bind u1 = go mu11 mu21 in
              let%bind u2 = go mu12 mu22 in
              return (List.unordered_append u1 u2)
          | _ -> None)
      | Marginal (mu2', idx_list) -> (
          match mu1 with
          | Marginal (mu1', idx_list1) ->
              let%bind () =
                Option.some_if (List.equal equal_int idx_list idx_list1) ()
              in
              go mu1' mu2'
          | DeltaV _ (* TODO *) | DeltaI _ (* TODO *) | Id _ -> None
          | BernoulliF _ | BernoulliI _ | Uniform _ | IndepProd _ | Bind _ ->
              None)
      | Bind (x2, mu2', e2) -> (
          match mu1 with
          (* Two push-forwards match when they push the same function forward,
             and then their sources have to unify.

             The bodies are compared up to α only -- expressions in them are
             not themselves unified, so an evar occurring inside a body is not
             solved here. That is the same approximation the cases above make,
             and matching expressions is Match_distributions' job, not this
             function's. *)
          | Bind (x1, mu1', e1) ->
              let%bind () = Option.some_if (equal_bind_bodies x1 e1 x2 e2) () in
              go mu1' mu2'
          (* A Bind whose body is the identity is the distribution it ranges
             over, but recognizing that is Ir.Distribution.simplify_distribution's
             job, run on the push-forward's answer; nothing is normalized
             here. *)
          | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
          | IndepProd _ | Marginal _ | Id _ ->
              None)
      | Id x2 -> (
          if is_existential_variable x2 then
            (* If x2 is an existential variable, just instantiate it *)
            return [ UEDistr (x2, mu1) ]
          else
            (* Else it still matches itself *)
            match mu1 with
            | Id x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Bind _ | Uniform _ ->
                None)
    in
    go mu1 mu2
