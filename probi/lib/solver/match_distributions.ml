open Ir.Types
open Ir.Program_states
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open Smtencoding.Invert_functions
open State_t
open Base
open Base.Option.Let_syntax

(** Gets the list of existential variables in a distribution. *)
let rec get_distr_evars (mu : distribution) : annotated_identifier list =
  match mu with
  | BernoulliF _ -> []
  | Uniform _ -> []
  | BernoulliI id | Id id ->
      if is_existential_variable id.tau then [ id ] else []
  | IndepProd (mu1, mu2) -> get_distr_evars mu1 @ get_distr_evars mu2

type unifier =
  | UEDistr of annotated_identifier * distribution
  | UEBasicV of annotated_identifier * value
  | UEBasicI of annotated_identifier * annotated_identifier

(** Unify two distributions, under the assumption that mu1 has no evars.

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
          | BernoulliI _ | Uniform _ | IndepProd _ | Id _ -> None)
      | BernoulliI x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            match mu1 with
            | BernoulliF p1 -> [ UEBasicV (x2, RealV p1) ] |> return
            | BernoulliI x1 -> [ UEBasicI (x2, x1) ] |> return
            | Uniform _ | IndepProd _ -> None
            | Id _ -> None
          else
            (* Else it still matches itself *)
            match mu1 with
            | BernoulliI x1 ->
                Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | IndepProd _ | Uniform _ | Id _ -> None)
      | Uniform n2 -> (
          match mu1 with
          | BernoulliF _ | BernoulliI _ | IndepProd _ -> None
          | Uniform n1 -> Option.some_if (Int.equal n1 n2) []
          | Id _ -> None)
      | IndepProd (mu21, mu22) -> (
          match mu1 with
          | IndepProd (mu11, mu12) ->
              let%bind u1 = go mu11 mu21 in
              let%bind u2 = go mu12 mu22 in
              return (List.unordered_append u1 u2)
          | _ -> None)
      | Id x2 -> (
          if is_existential_variable x2.tau then
            (* If x2 is an existential variable, just instantiate it *)
            return [ UEDistr (x2, mu1) ]
          else
            (* Else it still matches itself *)
            match mu1 with
            | Id x1 -> Option.some_if (equal_annotated_identifier x1 x2) []
            | BernoulliF _ | BernoulliI _ | IndepProd _ | Uniform _ -> None)
    in
    go mu1 mu2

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

(** Decides whether two expressions e1 and e2 are equal in the context. *)
let are_expr_equal (e1 : typed_expr) (e2 : typed_expr) : bool =
  (* TODO implementation can be improved *)
  equal_typed_expr e1 e2

(* ========================================================================== *)

(* Checks that mu1 is uniform, returns the output type *)
let match_unif_transform_check_mu (mu : distribution) : basic_var_type option =
  match mu with
  | BernoulliF 0.5 -> return TBoolean
  | BernoulliF _ -> None
  | BernoulliI _ -> None (* TODO approximation *)
  | Uniform n -> return (TIntegerBounded n)
  | IndepProd (_mu1, _mu2) ->
      None
      (* Not supported yet *)
      (* let%bind tau_1 = match_unif_transform_check_mu mu1 in
      let%bind tau_2 = match_unif_transform_check_mu mu2 in
      return (TPair (tau_1, tau_2)) *)
  | Id _ -> None (* TODO approximation *)

let match_unif_transform_check_own (lambda : quantified_identifier list)
    (_gamma : typed_expr list) (_p : assertion) (y_vex : var_set) : unit option
    =
  let lambda_vars = List.map lambda ~f:to_identifier in
  Set.fold_result y_vex ~init:() ~f:(fun () x ->
      (* TODO improve this check. Right now we say we only own quantified variables *)
      Result.ok_if_true
        (List.mem ~equal:equal_identifier lambda_vars x)
        ~error:())
  |> Result.ok

(* Doesn't get y_vec because it also needs types of variables, so it extracts them directly from e1' *)
let match_unif_transform_check_f_inv (ctx : Z3.context) (e1' : typed_expr)
    (x : annotated_identifier) : unit option =
  Option.some_if (is_invertible ctx e1' x) ()

(** Matches expressions through UNIF-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly. *)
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
   let e1_name = fresh_name ~prefix:"ut_var1" (fv_expr e2) in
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
   let y_vec = remove (fv_expr e2') e1_name in
   (* P entails ownership of all variables in y_vec *)
   let%bind () = match_unif_transform_check_own lambda gamma p y_vec in
   (* e2' defines a function invertible in e1_name, for every value of y_vec *)
   let%bind () = match_unif_transform_check_f_inv ctx e2' e1_var in
   return ())
  |> Option.is_some

(* ========================================================================== *)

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

(** Given expression E and distribution µ, looks for a matching (E ~ µ) in
    assertion P.

    - a conditional C µ -> v . |v = E| matches.
    - if µ is uniform, a (E1 ~ µ) matches if there is an invertible function f
      such that E = f(E1). Note that in that case you should consume (E1 ~ µ)
      but you condition on (E ~ µ) also in P.

    Returns a matching assertion, the rest of *-conjuncts in P and the
    unification needed. Note that, in the case of E = f(E1), the matching
    assertion is (E ~ µ) even though it technically doesn't appear in P. *)
let find_matching_distr (ctx : Z3.context) (lambda : quantified_identifier list)
    (gamma : typed_expr list) (p0 : assertion) (e : typed_expr)
    (mu : distribution) : (distr_match * assertion list * unifier list) option =
  let e = recompute_types e in
  let rec go (p : assertion) =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> None
    | And _ -> None
    | Exist (_, _, _) -> None
    | Dist (e1, mu1) ->
        let e1 = recompute_types e1 in
        (* Can match either equal expression, or through unif_transform *)
        let matches =
          are_expr_equal e1 e
          || match_unif_transform ctx lambda gamma p0 e1 mu1 e
        in
        let%bind () = Option.some_if matches () in
        let%bind unifiers = unify_distrs mu1 mu in
        return (DMDist (e, mu1), [], unifiers)
    | Conditioning { eta; v; exprs; p } ->
        (* First, look for an expression that matches E *)
        (* TODO add match_unif_transform here too? *)
        let%bind _ = List.find exprs ~f:(are_expr_equal e) in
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
