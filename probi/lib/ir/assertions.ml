(** Internal representation (IR) for assertions *)

open Types
open Program_states
open Freevars
open Distribution
open Expr
open Base
open Base.Or_error.Let_syntax

type assertion = {
  p : assertion_tree;
  and_star_simplified : bool; [@equal fun _ _ -> true]
  precise : bool; [@equal fun _ _ -> true]
}
(** Decorated assertions *)

and decorated_conditioning = {
  eta : distribution;
  v : identifier;
  exprs : typed_expr list;
      (* Expressions |E = v| that partitions a conditioning. We only store the
         E (v must be the conditioning variable) *)
  p : assertion;
}

and assertion_tree =
  | Pure of typed_expr
  | Sure of typed_expr
  | Dist of typed_expr * distribution
  | Relational of typed_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Conditioning of decorated_conditioning
[@@deriving eq, show { with_path = false }]

(** Check if an assertion is precise (conservative approximation) *)
let rec compute_is_precise (p : assertion_tree) : bool =
  match p with
  | Pure _ -> true
  | And _ -> false
  | Star ps -> List.for_all ~f:(fun p' -> compute_is_precise p'.p) ps
  | Exist _ -> false
  | Dist _ -> true
  | Sure _ -> true
  | Conditioning { p; eta = _eta; v = _v; exprs } ->
      (not (List.is_empty exprs)) && compute_is_precise p.p
  | Relational _ -> false

let assertion_of_assertion_tree ?(and_star_simplified : bool = false)
    (p : assertion_tree) : assertion =
  { p; and_star_simplified; precise = compute_is_precise p }

let aoat = assertion_of_assertion_tree

let pure_true =
  Pure { expr = ValB true; tau = TBoolean } |> aoat ~and_star_simplified:true

(* Deconstructors *)
let is_star (p : assertion) : assertion list option =
  match p.p with Star ps -> Some ps | _ -> None

let is_and (p : assertion) : assertion list option =
  match p.p with And ps -> Some ps | _ -> None

let is_dist (p : assertion) : (typed_expr * distribution) option =
  match p.p with Dist (ai, mu) -> Some (ai, mu) | _ -> None

let is_sure (p : assertion) : typed_expr option =
  match p.p with Sure b -> Some b | _ -> None

let is_sure_pure (p : assertion) : typed_expr option =
  match p.p with Sure b | Pure b -> Some b | _ -> None

let is_conditioning (p : assertion) : decorated_conditioning option =
  match p.p with Conditioning c -> Some c | _ -> None

let is_existential (p : assertion) : (identifier * var_type * assertion) option
    =
  match p.p with Exist (x, tau, p') -> Some (x, tau, p') | _ -> None

(* p == |e| \/ p == [e] *)
let match_pure_sure (e : typed_expr) (p : assertion) : bool =
  match is_sure_pure p with
  | None -> false
  | Some e' -> equal_typed_expr e (normalize_equalities e')

let match_true = match_pure_sure { expr = ValB true; tau = TBoolean }

(** Compute the set of free variables of an assertion *)
let rec fv (p : assertion) : var_set =
  match p.p with
  | Pure b -> fv_expr b
  | And ps | Star ps -> List.map ~f:fv ps |> List.fold ~init:empty ~f:union
  | Exist (x, _t, p) -> remove (fv p) x
  | Dist (a, mu) -> union (fv_expr a) (fv_distribution mu)
  | Sure b -> fv_expr b
  | Conditioning { eta; v; p; exprs = _ } ->
      union (fv_distribution eta) (remove (fv p) v)
  | Relational b -> fv_expr b

(* Substitutions *)

(** Renaming of variables in assertions *)
let rec rename_variable (oldx : identifier) (newx : annotated_identifier)
    (p : assertion) : assertion =
  let r = rename_variable oldx newx in
  (match p.p with
    | Pure b -> Pure (rename_var_expr oldx newx b)
    | And ps -> And (List.map ~f:r ps)
    | Star ps -> Star (List.map ~f:r ps)
    | Exist (x, tau, p) ->
        Exist (x, tau, if equal_identifier x oldx then p else r p)
    | Dist (ia, mu) ->
        Dist (rename_var_expr oldx newx ia, rename_var_distribution oldx newx mu)
    | Sure b -> Sure (rename_var_expr oldx newx b)
    | Conditioning { eta; v; p; exprs } ->
        if equal_identifier v oldx then p.p
        else
          Conditioning
            {
              eta = rename_var_distribution oldx newx eta;
              v;
              p = r p;
              exprs = List.map ~f:(rename_var_expr oldx newx) exprs;
            }
    | Relational ib -> Relational (rename_var_expr oldx newx ib))
  |> aoat

(* Instantiate a variable in assertion p with a value. *)
let replace_var (x : annotated_identifier) (v : value) (p : assertion) :
    assertion Or_error.t =
  let rec go (p : assertion) =
    (match p.p with
      | Pure b ->
          let%map b = replace_var_expr x v b in
          Pure b
      | And ps ->
          let%map ps = List.map ~f:go ps |> Or_error.all in
          And ps
      | Star ps ->
          let%map ps = List.map ~f:go ps |> Or_error.all in
          Star ps
      | Exist (name, tau, p) ->
          let%map p = if equal_identifier name x.id then return p else go p in
          Exist (name, tau, p)
      | Dist (ia, mu) ->
          let%bind ia' = replace_var_expr x v ia in
          let%map mu' = replace_var_distribution x v mu in
          Dist (ia', mu')
      | Sure b ->
          let%map b = replace_var_expr x v b in
          Sure b
      | Conditioning { eta; v = v_cond; p; exprs } ->
          if equal_identifier v_cond x.id then return p.p
          else
            let%bind p' = go p in
            let%map exprs' =
              List.map ~f:(replace_var_expr x v) exprs |> Or_error.all
            in
            Conditioning { eta; v = v_cond; p = p'; exprs = exprs' }
      | Relational ib ->
          let%map ib' = replace_var_expr x v ib in
          Relational ib')
    >>| aoat
  in
  go p

(* Substitution of variable with an expression in assertions. *)
let subst_var (x : annotated_identifier) (subst : typed_expr) (p : assertion) :
    assertion Or_error.t =
  let rec go (p : assertion) =
    (match p.p with
      | Pure b ->
          let%map b = subst_var_expr x subst b in
          Pure b
      | And ps ->
          let%map ps = List.map ~f:go ps |> Or_error.all in
          And ps
      | Star ps ->
          let%map ps = List.map ~f:go ps |> Or_error.all in
          Star ps
      | Exist (name, tau, p) ->
          let%map p = if equal_identifier name x.id then return p else go p in
          Exist (name, tau, p)
      | Dist (ia, mu) ->
          let%bind ia' = subst_var_expr x subst ia in
          let%map mu' = subst_var_distribution x subst mu in
          Dist (ia', mu')
      | Sure b ->
          let%map b = subst_var_expr x subst b in
          Sure b
      | Conditioning { eta; v = v_cond; p; exprs } ->
          if equal_identifier v_cond x.id then return p.p
          else
            let%bind p' = go p in
            let%map exprs' =
              List.map ~f:(subst_var_expr x subst) exprs |> Or_error.all
            in
            Conditioning { eta; v = v_cond; p = p'; exprs = exprs' }
      | Relational ib ->
          let%map ib' = subst_var_expr x subst ib in
          Relational ib')
    >>| aoat
  in
  go p

(** Replaces a distribution variable with a distribution in assertions *)
let replace_distr (x : annotated_identifier) (eta : distribution)
    (p : assertion) : assertion Or_error.t =
  let%bind x_output_type =
    get_distribution_output_type x.tau.var_type
    |> Or_error.of_option
         ~error:
           (Error.createf
              "Can't replace non-distribution variable %s with a distribution"
              x.id)
  in
  let%bind () =
    Result.ok_if_true
      (is_same_type x_output_type (output_type_of_distribution eta))
      ~error:
        (Error.createf
           "Type mismatch in replacement of distribution variable %s : %s, \
            replacement has type %s"
           x.id
           (show_var_type x.tau.var_type)
           (show_var_type (TDistribution (output_type_of_distribution eta))))
  in
  let rec go (p : assertion) : assertion Or_error.t =
    match p.p with
    | Pure b ->
        let%map b = replace_distr_expr x eta b in
        Pure b |> aoat
    | Sure b ->
        let%map b = replace_distr_expr x eta b in
        Sure b |> aoat
    | Dist (e, mu) ->
        let%bind e = replace_distr_expr x eta e in
        let%map mu = replace_distr_distribution x eta mu in
        Dist (e, mu) |> aoat
    | Relational b ->
        let%map b = replace_distr_expr x eta b in
        Relational b |> aoat
    | And ps ->
        let%map ps = List.map ps ~f:go |> Result.all in
        And ps |> aoat
    | Star ps ->
        let%map ps = List.map ps ~f:go |> Result.all in
        Star ps |> aoat
    | Exist (name, tau, p) ->
        let%map p = if equal_identifier name x.id then return p else go p in
        Exist (name, tau, p) |> aoat
    | Conditioning { eta = eta_cond; v = v_cond; p; exprs } ->
        if equal_identifier v_cond x.id then return p
        else
          let%bind p' = go p in
          let%bind eta_cond = replace_distr_distribution x eta eta_cond in
          let%map exprs' =
            List.map ~f:(replace_distr_expr x eta) exprs |> Or_error.all
          in
          Conditioning { eta = eta_cond; v = v_cond; p = p'; exprs = exprs' }
          |> aoat
  in
  go p
