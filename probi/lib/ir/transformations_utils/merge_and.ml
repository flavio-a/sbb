(** Syntactic transformations of assertions that preserve the semantics *)

open Basic
open Types
open Distribution
open Expr
open Environment
open Assertions
open Base

let aoat = assertion_of_assertion_tree

(* Applies [(E x . P) /\ Q] -> [E x. (P /\ Q)] This is sound if all names are unique *)
let lift_exists_above_and (ps : assertion list) :
    (identifier * var_type) list * assertion list =
  List.fold_map ps ~init:[] ~f:(fun acc p_inner ->
      match p_inner.p with
      | Exist (x, tau_x, p') -> ((x, tau_x) :: acc, p')
      | _ -> (acc, p_inner))

type distr_kind = Forall of typed_expr | Exists | Fixed [@@deriving eq]

let get_mu_output_type (vars : variables_environment) (mu : distribution) :
    distr_kind * basic_var_type =
  match mu with
  | Id x -> (
      let { qualifier; _ } =
        List.Assoc.find_exn ~equal:equal_identifier vars x.id
      in
      match qualifier with
      | EnvVarUniversal e -> (Forall e, output_type_of_distribution mu)
      | EnvVarExistential -> (Exists, output_type_of_distribution mu)
      | EnvVarProgram | EnvVarConditioning | EnvVarSelfConstraint ->
          failwith "shouldn't happen")
  | _ -> (Fixed, output_type_of_distribution mu)

let fold_first ~(init : 'a -> 'acc) ~(f : 'acc -> 'a -> 'acc) (xs : 'a list) :
    'acc =
  List.fold ~init:None
    ~f:(fun acc x ->
      match acc with None -> Some (init x) | Some acc -> Some (f acc x))
    xs
  |> Option.value_exn

let combine_output_types (mu_list : basic_var_type list) : var_type =
  TDistribution
    (mu_list |> fold_first ~init:Fn.id ~f:(fun acc tau -> TPair (acc, tau)))

let combine_expressions : typed_expr list -> typed_expr =
  fold_first ~init:Fn.id ~f:(fun acc e ->
      { expr = Binop (Comma, acc, e); tau = TPair (acc.tau, e.tau) })

let combine_prod_distributions : distribution list -> distribution =
  fold_first ~init:Fn.id ~f:(fun acc mu -> IndepProd (acc, mu))

(* Implements [x1 ~ mu1 * x2 ~ mu2] -> [(x1, x2) ~ (mu1 ⊗ mu2)] *)
let merge_distr_star (p : assertion) : assertion =
  match p.p with
  | Star ps -> (
      let e_mu_list =
        List.map ps ~f:(fun p ->
            match p.p with Dist (expr, mu) -> Some (expr, mu) | _ -> None)
        |> Option.all
      in
      match e_mu_list with
      | None -> p
      | Some e_mu_list ->
          let expr = combine_expressions (List.map ~f:fst e_mu_list) in
          let mu = combine_prod_distributions (List.map ~f:snd e_mu_list) in
          Dist (expr, mu) |> aoat)
  | _ -> p

let first (t, _, _, _) = t
let second (_, t, _, _) = t
let fourth (_, _, _, t) = t

let combine_names (mu_list : distribution list) : identifier =
  List.map mu_list ~f:show_distribution |> String.concat ~sep:"-"

(* The constraint is an ∧ of all the marginals. *)
let make_marginals_constraints
    (mu_list : ('a * distribution * distr_kind * basic_var_type) list)
    (mu : distribution) : typed_expr =
  mu_list
  (* Traverse the list of marginals keeping track of what's the current index in
       the type of mu. Adds the constraint on the marginal of the current
       distribution using that index. *)
  |> List.fold
       ~init:(0, { tau = TBoolean; expr = ValB true })
       ~f:(fun (idx, constrs) (_, mu_local, _, tau_out_local) ->
         let idxs_len = List.length (flatten_pair_types tau_out_local) in
         let idxs = List.init idxs_len ~f:(( + ) idx) in
         let expr = MarginalsEq (mu, idxs, mu_local) in
         ( idx + idxs_len,
           {
             tau = TBoolean;
             expr = Binop (And, constrs, { tau = TBoolean; expr });
           } ))
  |> snd

(* If all mus are existentially quantified, replace them with a single existential quantifier *)
let all_existentials
    (mu_list : (typed_expr * distribution * distr_kind * basic_var_type) list) :
    ('a option * assertion) option =
  if
    not
      (List.for_all mu_list ~f:(fun (_, _, k, _) -> equal_distr_kind Exists k))
  then None
  else
    let var_type = combine_output_types (List.map mu_list ~f:fourth) in
    let expr = combine_expressions (List.map mu_list ~f:first) in
    let id = combine_names (List.map mu_list ~f:second) in
    let new_dist : distribution =
      Id { id; idx = None; tau = { var_type; qualifier = VarExistential } }
    in
    let constr = make_marginals_constraints mu_list new_dist in
    let assertion =
      Exist
        ( id,
          var_type,
          Star [ Pure constr |> aoat; Dist (expr, new_dist) |> aoat ] |> aoat )
      |> aoat
    in
    Some (None, assertion)

(* If all mus are universally or fixed quantified, adds a single universal
   quantifier with the right constraints on the marginals *)
let all_universal_fixed (vars : variables_environment)
    (mu_list : (typed_expr * distribution * distr_kind * basic_var_type) list) :
    ((identifier * env_var_type) option * assertion) option =
  if List.exists mu_list ~f:(fun (_, _, k, _) -> equal_distr_kind Exists k) then
    (* If there is one existentially quantified variable, nothing *)
    None
  else
    let var_type = combine_output_types (List.map ~f:fourth mu_list) in
    let expr = combine_expressions (List.map ~f:first mu_list) in
    let id = combine_names (List.map ~f:second mu_list) in
    (* Look for id in vars. If it finds it already, assumes that it's the right thing *)
    let already_found = List.Assoc.mem ~equal:equal_identifier vars id in
    let new_dist : distribution =
      Id { id; idx = None; tau = { var_type; qualifier = VarUniversal } }
    in
    let constr = make_marginals_constraints mu_list new_dist in
    let evt : env_var_type = { var_type; qualifier = EnvVarUniversal constr } in
    let assertion = Dist (expr, new_dist) |> aoat in
    Some (Option.some_if (not already_found) (id, evt), assertion)

(** Transform [x1 ~ mu1 ∧ x2 ~ mu2] -> [(x1, x2) ~ mu12]. Output the new
    assertion and the new variable [mu12], together with its qualifier (that may
    contain additional constraints). *)
let merge_and_dist_toplevel (vars : variables_environment) (p : assertion) :
    ((identifier * env_var_type) option * assertion) option =
  match (simplify_and_star p).p with
  | And ps ->
      let exists, ps = lift_exists_above_and ps in
      let ps = List.map ps ~f:merge_distr_star in
      let vars_e =
        List.fold exists ~init:vars ~f:(fun acc (x, var_type) ->
            (x, { var_type; qualifier = EnvVarExistential }) :: acc)
      in
      (* We get the E and mu out of all E ~ mu, if any of them is not a E ~ mu
         then None *)
      List.map ps ~f:(fun p ->
          match p.p with Dist (expr, mu) -> Some (expr, mu) | _ -> None)
      |> Option.all
      |> Option.map
           ~f:
             (List.map ~f:(fun (e, mu) ->
                  let k, tau = get_mu_output_type vars_e mu in
                  (e, mu, k, tau)))
         (* We start checking cases. *)
      |> Option.bind ~f:(fun e_mu_tau_list ->
          Option.first_some
            (all_existentials e_mu_tau_list)
            (all_universal_fixed vars_e e_mu_tau_list))
  | _ -> None

(** Recursively applies merge_and_dist_toplevel.

    CAVEAT: this is not always a sound replacement. It may transform a true
    entailment in a false one (and maybe vice-versa). *)
let rec merge_and_dist (vars : variables_environment) (p : assertion) :
    variables_environment * assertion =
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ -> (vars, p)
  | And ps -> (
      let vars', ps' = List.fold_map ps ~init:vars ~f:merge_and_dist in
      match merge_and_dist_toplevel vars' (And ps' |> aoat) with
      | None -> (vars', And ps' |> aoat)
      | Some (None, p'') -> (vars', p'')
      | Some (Some new_mu, p'') -> (vars' @ [ new_mu ], p''))
  | Star ps ->
      let vars', ps' = List.fold_map ps ~init:vars ~f:merge_and_dist in
      (vars', Star ps' |> aoat)
  | Exist (x, tau, p') ->
      let vars' =
        List.Assoc.add ~equal:equal_identifier vars x
          { var_type = tau; qualifier = EnvVarExistential }
      in
      let vars'', p'' = merge_and_dist vars' p' in
      let vars''' = List.Assoc.remove ~equal:equal_identifier vars'' x in
      (vars''', Exist (x, tau, p'') |> aoat)
  | Conditioning { eta; v; exprs; p } ->
      let vars', p' = merge_and_dist vars p in
      (vars', Conditioning { eta; v; exprs; p = p' } |> aoat)
