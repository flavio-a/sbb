(** Syntactic transformations of assertions that preserve the semantics *)

open Basic
open Types
open Distribution
open Expr
open Environment
open Assertions
open Freevars
open Rename
open Base
open Option.Let_syntax

(* Applies [(E x . P) ∧ Q] -> [E x. (P ∧ Q)]. Performs α-conversion if needed. *)
let lift_exists_above_and (ps : assertion list) :
    (identifier * var_type) list * assertion list =
  let fvs = fv (And ps |> aoat) in
  List.fold_map ps ~init:[] ~f:(fun acc p_inner ->
      match p_inner.p with
      | Exist (x, tau_x, p') ->
          let fvs' =
            Set.union fvs (List.map acc ~f:fst |> Set.of_list (module String))
          in
          if Set.mem fvs' x then
            let new_x = fresh_name ~prefix:x fvs' in
            let annotated_new_x =
              {
                id = new_x;
                tau = { var_type = tau_x; qualifier = VarExistential };
                idx = None;
              }
            in
            ((new_x, tau_x) :: acc, rename_variable x annotated_new_x p')
          else ((x, tau_x) :: acc, p')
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

let combine_names (mu_list : distribution list) : identifier =
  "#evar#" ^ (List.map mu_list ~f:show_distribution |> String.concat ~sep:"-")

(* The constraint is an ∧ of all the marginals. *)
let make_marginals_constraints
    (mu_list : ('a * distribution * basic_var_type) list) (mu : distribution) :
    typed_expr =
  mu_list
  (* Traverse the list of marginals keeping track of what's the current index in
       the type of mu. Adds the constraint on the marginal of the current
       distribution using that index. *)
  |> List.fold
       ~init:(0, { tau = TBoolean; expr = ValB true })
       ~f:(fun (idx, constrs) (_, mu_local, tau_out_local) ->
         let idxs_len = List.length (flatten_pair_types tau_out_local) in
         let idxs = List.init idxs_len ~f:(( + ) idx) in
         let expr = MarginalEq (mu, idxs, mu_local) in
         ( idx + idxs_len,
           {
             tau = TBoolean;
             expr = Binop (And, constrs, { tau = TBoolean; expr });
           } ))
  |> snd

let first (t, _, _) = t
let second (_, t, _) = t
let third (_, _, t) = t

(** Transform [x1 ~ mu1 ∧ x2 ~ mu2] into
    [∃ mu12 . ([marginals(mu12) = (mu1, mu2)] ∧ (x1, x2) ~ mu12)]. *)
let merge_and_dist_toplevel (ps : assertion list) : assertion option =
  let exists, ps = lift_exists_above_and ps in
  (* If directly below the ∧ there's a * of two distributions, merge that to
     enable more ∧-merging. *)
  let ps = List.map ps ~f:merge_distr_star in
  (* We get the E and mu out of all E ~ mu. If any of them is not a E ~ mu then
     None *)
  let%map mu_list =
    List.map ps ~f:(fun p ->
        match p.p with Dist (expr, mu) -> Some (expr, mu) | _ -> None)
    |> Option.all
  in
  let e_mu_list =
    List.map mu_list ~f:(fun (e, mu) -> (e, mu, output_type_of_distribution mu))
  in
  let var_type = combine_output_types (List.map e_mu_list ~f:third) in
  let expr = combine_expressions (List.map e_mu_list ~f:first) in
  let id = combine_names (List.map e_mu_list ~f:second) in
  let new_dist : distribution =
    Id { id; idx = None; tau = { var_type; qualifier = VarExistential } }
  in
  let constr = make_marginals_constraints e_mu_list new_dist in
  let assertion =
    Exist
      ( id,
        var_type,
        Star [ Pure constr |> aoat; Dist (expr, new_dist) |> aoat ] |> aoat )
    |> aoat
  in
  (* Wrap in all the existentials lifted before *)
  List.fold exists ~init:assertion ~f:(fun p' (x, tau_x) ->
      Exist (x, tau_x, p') |> aoat)

(** Recursively applies merge_and_dist_toplevel. *)
let rec merge_and_dist (p : assertion) : assertion =
  match (simplify_and_star p).p with
  | Pure _ | Sure _ | Dist _ | Relational _ -> p
  | And ps -> (
      let ps' = List.map ps ~f:merge_and_dist in
      match merge_and_dist_toplevel ps' with
      | None -> And ps' |> aoat
      | Some p'' -> p'')
  | Star ps ->
      let ps' = List.map ps ~f:merge_and_dist in
      Star ps' |> aoat
  | Exist (x, tau, p') ->
      let p'' = merge_and_dist p' in
      Exist (x, tau, p'') |> aoat
  | Conditioning { eta; v; exprs; p } ->
      let p' = merge_and_dist p in
      Conditioning { eta; v; exprs; p = p' } |> aoat
