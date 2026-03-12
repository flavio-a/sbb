open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Transformations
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

let apply_unifier_expr (e : typed_expr) (unifier : unifier) : typed_expr =
  match unifier with
  | UEDistr (x, mu) -> replace_distr_expr x mu e |> Or_error.ok_exn
  | UEBasicV (x, v) -> replace_var_expr x v e |> Or_error.ok_exn
  | UEBasicI (x, y) -> rename_var_expr x.id y e

(* Given a context (a list of true expressions) and two expressions e1 and e2
   decides whether they are equal in the context. *)
let are_expr_equal (_context : typed_expr list) (e1 : typed_expr)
    (e2 : typed_expr) : bool =
  (* TODO implementation can be improved *)
  equal_typed_expr e1 e2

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

    A conditional C µ -> v . |v = E| matches. Returns a matching assertion, the
    rest of *-conjuncts in P and the unification needed. *)
let find_matching_distr (context : typed_expr list) (e : typed_expr)
    (mu : distribution) (p : assertion) :
    (distr_match * assertion list * unifier list) option =
  let rec go (p : assertion) =
    match p.p with
    | Pure _ | Sure _ | Relational _ -> None
    | And _ -> None
    | Exist (_, _, _) -> None
    | Dist (e1, mu1) ->
        let%bind () = Option.some_if (are_expr_equal context e e1) () in
        let%bind unifiers = unify_distrs mu1 mu in
        return (DMDist (e1, mu1), [], unifiers)
    | Conditioning { eta; v; exprs; p } ->
        (* First, look for an expression that matches E *)
        let%bind _ = List.find exprs ~f:(are_expr_equal context e) in
        (* If there is one, checks if mu and eta are unifiable *)
        let%bind unifiers = unify_distrs eta mu in
        return (DMConditioning { eta; v; exprs; p }, [], unifiers)
    | Star ps ->
        (* Goes through ps and gets a match *)
        let res, ps' = find_map_and_rest ps ~f:go in
        let%bind p', ps'', unifiers = res in
        return (p', ps'' @ ps', unifiers)
  in
  go (simplify_and_star p)
