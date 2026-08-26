open Ir.Types
open Ir.Program_states
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open Smtencoding.Invert_functions
open Unifiers
open State_t
open Base
open Base.Option.Let_syntax

(* ========================================================================== *)
(* Unifiers *)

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
          | Marginal _ | Id _ ->
              None)
      | BernoulliI x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | BernoulliF p1 -> [ UEBasicV (x2, RealV p1) ] |> return
            | BernoulliI x1 -> [ UEBasicI (x2, x1) ] |> return
            | DeltaV (BooleanV b) ->
                [ UEBasicV (x2, RealV (if b then 1.0 else 0.0)) ] |> return
            | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _ | Marginal _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | BernoulliI x1 ->
                Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | Uniform _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Id _ ->
                None)
      | Uniform n2 -> (
          match mu1 with
          | Uniform n1 -> Option.some_if (Int.equal n1 n2) []
          | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
          | Marginal _ ->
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
          | BernoulliI _ | Marginal _ | Id _ ->
              None)
      | DeltaI x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | DeltaV v -> [ UEBasicV (x2, v) ] |> return
            | DeltaI x1 -> [ UEBasicI (x2, x1) ] |> return
            | BernoulliF _ | BernoulliI _ -> None (* TODO *)
            | Uniform _ | IndepProd _ | Marginal _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | DeltaI x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | IndepProd _
            | Marginal _ | Id _ ->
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
          | BernoulliF _ | BernoulliI _ | Uniform _ | IndepProd _ -> None)
      | Id x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            return [ UEDistr (x2, mu1) ]
          else
            (* Else it still matches itself *)
            match mu1 with
            | Id x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | DeltaV _ | DeltaI _ | IndepProd _
            | Marginal _ | Uniform _ ->
                None)
    in
    go mu1 mu2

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

(* ========================================================================== *)
(* find_match_distr, parametric on the matching of expressions *)

(* Returns an evaluation of f that returns Some, and returns None if there is no
   such element. Also returns the rest of the list. *)
let find_map_and_rest ~(f : 'a -> 'b option) : 'a list -> 'b option * 'a list =
  let rec go (acc : 'a list) (xs : 'a list) =
    match xs with
    | [] -> (None, List.rev acc)
    | x :: xs -> (
        match f x with
        | None -> go (x :: acc) xs
        | Some v -> (Some v, List.rev_append acc xs))
  in
  go []

type distr_match =
  | DMDist of typed_expr * distribution
  | DMConditioning of decorated_conditioning

type matches_function = typed_expr -> distribution -> bool
(** Parameters are E1 and µ1 respectively. It must return true if [E1 ~ µ1] in P
    matches [E ~ µ] in Q *)

(** Given expression E and distribution µ, looks for a matching [E ~ µ] in
    assertion P0.

    - the simple [E ~ µ] matches.
    - a conditional [C µ -> v . |v = E|] matches.
    - if µ1 is uniform, [E1 ~ µ1] matches if there is an invertible function f
      such that E = f(E1).

    Returns a matching assertion, the rest of *-conjuncts in P and the
    unification needed.

    Note that, in the case of E = f(E1), the matching assertion is [E ~ µ] even
    though it doesn't appear in P. This is implicitly adding a "change of
    variable" in P between E and E1, that is sound when P is precise. *)
let find_matching_distr_equality ~(matches : matches_function) (p0 : assertion)
    (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
  let e = recompute_types e in
  let rec go (p : assertion) =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> None
    | And _ -> None
    | Exist (_, _, _) -> None
    | Dist (e1, mu1) ->
        let e1 = recompute_types e1 in
        let%bind () = Option.some_if (matches e1 mu1) () in
        let%bind unifiers = unify_distrs mu1 mu in
        return (DMDist (e, mu1), [], unifiers)
    | Conditioning { eta; v; exprs; p } ->
        (* First, look for an expression that matches E *)
        (* TODO add match_unif_transform here too? *)
        let%bind _ = List.find exprs ~f:(fun e1 -> matches e1 eta) in
        (* If there is one, checks if mu and eta are unifiable *)
        let%bind unifiers = unify_distrs eta mu in
        return (DMConditioning { eta; v; exprs; p }, [], unifiers)
    | Star ps ->
        (* Goes through ps and gets a match *)
        let res, ps' = find_map_and_rest ps ~f:go in
        let%bind p', ps'', unifiers = res in
        return (p', ps'' @ ps', unifiers)
  in
  go (simplify_and_star p0)

(** Decides whether two expressions e1 and e2 are equal in the context. *)
let are_expr_equal (e1 : typed_expr) (e2 : typed_expr) : bool =
  (* TODO implementation can be improved *)
  equal_typed_expr e1 e2

(* ========================================================================== *)

(* Checks that mu1 is uniform, returns the output type *)
let rec match_unif_transform_check_mu (mu : distribution) :
    basic_var_type option =
  match mu with
  | BernoulliF 0.5 -> return TBoolean
  | BernoulliF _ -> None
  | BernoulliI _ -> None (* TODO approximation *)
  | Uniform n -> return (TIntegerBounded n)
  | DeltaV _ -> None (* TODO approximation *)
  | DeltaI _ -> None (* TODO approximation *)
  | IndepProd (mu1, mu2) ->
      (* The independent product is uniform iff both mu1 and mu2 are *)
      let%bind tau_1 = match_unif_transform_check_mu mu1 in
      let%bind tau_2 = match_unif_transform_check_mu mu2 in
      return (TPair (tau_1, tau_2))
  | Marginal (_mu, _idx_list) -> None (* Not supported yet *)
  | Id _ -> None (* TODO approximation *)

(** Check if P entails "determinization" of all variables in y_vex.

    P entails determinization of variable [[y]] if
    - [[y]] is already deterministic (ie. quantified)
    - P is precise and entails ownership of [[y]] *)
let match_unif_transform_check_determinism (lambda : quantified_identifier list)
    (_gamma : typed_expr list) (p : assertion)
    (y_vex : annotated_identifier list) : unit option =
  let lambda_vars = List.map lambda ~f:to_identifier in
  let is_quantified x = List.mem ~equal:equal_identifier lambda_vars x.id in
  let match_own_in_p (x : annotated_identifier) : bool =
    let tau_x = get_basic_type x.tau.var_type |> Option.value_exn in
    let mux_name =
      fresh_name ~prefix:"!mux" (union (of_list lambda_vars) (fv p))
    in
    let mux : distribution =
      Id
        {
          id = mux_name;
          idx = None;
          tau = { var_type = TDistribution tau_x; qualifier = VarExistential };
        }
    in
    let x : typed_expr = { expr = Id x; tau = tau_x } in
    find_matching_distr_equality
      ~matches:(fun e1 _ -> are_expr_equal x e1)
      p x mux
    |> Option.is_some
  in
  let is_deterministic =
    if p.precise then fun x -> is_quantified x || match_own_in_p x
    else fun x -> is_quantified x
  in
  List.for_all y_vex ~f:is_deterministic |> Fn.flip Option.some_if ()

(* Doesn't get y_vec because it also needs types of variables, so it extracts them directly from e1' *)
let match_unif_transform_check_f_inv (ctx : Z3.context) (e1' : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : unit option
    =
  Option.some_if (is_invertible ctx e1' y_vec x) ()

(** Matches expressions through UNIF-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)] *)
let match_unif_transform (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e1 : typed_expr) (mu1 : distribution) (e2 : typed_expr) :
    bool =
  ((* mu1 must be uniform *)
   let%bind tau_mu1 = match_unif_transform_check_mu mu1 in
   (* Printf.sprintf "match_unif_transform %s ~ %s \n %s" (show_typed_expr e1)
     (show_distribution mu1) (show_typed_expr e2)
   |> Stdlib.print_endline; *)
   (* e1 and e2 must have the same type *)
   let%bind () = Option.some_if (is_same_type e1.tau e2.tau) () in
   (* e1 must appear as a subexpression of e2 *)
   let fv_e2 = fv_expr e2 in
   let e1_prefix = "#x_inv" in
   let e1_name =
     if mem fv_e2 e1_prefix then e1_prefix
     else fresh_name ~prefix:e1_prefix fv_e2
   in
   let e1_var =
     {
       id = e1_name;
       idx = None;
       tau = { var_type = TBasic tau_mu1; qualifier = VarUniversal };
     }
   in
   let%bind e2' = replace_subexpression e1 e1_var e2 in
   (* Printf.sprintf "identified %s" (show_typed_expr e2') |> Stdlib.print_endline; *)
   (* The Y vector is made of all free variables in e2' except e1_name *)
   let y_vec =
     fv_annotated_expr e2'
     |> List.filter ~f:(fun y -> not (equal_identifier e1_name y.id))
   in
   (* P entails ownership of all variables in y_vec *)
   let%bind () = match_unif_transform_check_determinism lambda gamma p y_vec in
   (* e2' defines a function invertible in e1_name, for every value of y_vec *)
   let%bind () = match_unif_transform_check_f_inv ctx e2' y_vec e1_var in
   (* Printf.sprintf "matched!" |> Stdlib.print_endline; *)
   return ())
  |> Option.is_some

(* ========================================================================== *)
(* Interface *)

let find_matching_distr (ctx : Z3.context) (lambda : quantified_identifier list)
    (gamma : typed_expr list) (p : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  (* Printf.sprintf "looking for a match for %s ~ %s" (show_typed_expr e)
    (show_distribution mu)
  |> Stdlib.print_endline; *)
  find_matching_distr_equality
    ~matches:(fun e1 mu1 ->
      are_expr_equal e1 e || match_unif_transform ctx lambda gamma p e1 mu1 e)
    p e mu
  >>= checks_all_unifiers_deps lambda
