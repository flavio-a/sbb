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

(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)
let rec bunched_assertions (p : assertion) : assertion list =
  match p.p with
  | And ps | Star ps -> List.concat_map ~f:bunched_assertions ps
  | Pure _ | Exist _ | Sure _ | Conditioning _ | Relational _ | Dist _ -> [ p ]

(** See the [.mli]. *)
let sure_equalities (p : assertion) : (typed_expr * typed_expr) list =
  bunched_assertions p
  |> List.concat_map ~f:(fun p' ->
      match p'.p with Sure b -> split_and b | _ -> [])
  |> List.filter_map ~f:is_equality

(** See the [.mli]. *)
let partition_exprs ({ eta; v; p } : decorated_conditioning) : typed_expr list =
  (* The projections applied to v to reach an expression, outermost last: [snd
     (fst v)] is [[First; Second]], v itself is [[]]. *)
  let rec path_of (e : typed_expr) : expr_un_op list option =
    match e.expr with
    | Id x when equal_identifier v x.id -> Some []
    | Unop (((First | Second) as op), e') ->
        Option.map (path_of e') ~f:(fun path -> path @ [ op ])
    | _ -> None
  in
  (* Both orientations, since the body is not normalized: a fresh [c_unit_r]
     body has v on the left, [simplify_expr] may put it on the right. *)
  let entries =
    List.concat_map (sure_equalities p) ~f:(fun (a1, a2) ->
        List.filter_map
          [ (a1, a2); (a2, a1) ]
          ~f:(fun (proj, other) ->
            Option.map (path_of proj) ~f:(fun path -> (path, other))))
  in
  let equal_path = List.equal equal_expr_un_op in
  (* At [path], of type [tau]: the equations on [path] itself, in body order,
     then every pair one can put together from the aliases of the two
     components -- so an alias split by [simplify_expr] into its components is
     found again. *)
  let rec reassemble (path : expr_un_op list) (tau : basic_var_type) :
      typed_expr list =
    let direct =
      List.filter_map entries ~f:(fun (path', e) ->
          Option.some_if (equal_path path path') e)
    in
    let pairs =
      match tau with
      | TPair (t1, t2) ->
          List.concat_map
            (reassemble (path @ [ First ]) t1)
            ~f:(fun e1 ->
              List.map
                (reassemble (path @ [ Second ]) t2)
                ~f:(fun e2 ->
                  { expr = Binop (Comma, e1, e2); tau = TPair (e1.tau, e2.tau) }))
      | TBoolean | TIntegerBounded _ | TInteger | TReal -> []
    in
    direct @ pairs
  in
  (* Order-preserving dedup: [|v = x| * |v = x|] aliases x once *)
  reassemble [] (output_type_of_distribution eta)
  |> List.fold ~init:[] ~f:(fun acc e ->
      if List.mem acc e ~equal:equal_typed_expr then acc else e :: acc)
  |> List.rev

(** Check if an assertion is precise (conservative approximation) *)
let compute_is_precise (p : assertion_tree) : bool =
  match p with
  | Pure _ -> true
  | And _ -> false
  | Star ps -> List.for_all ~f:(fun p' -> p'.precise) ps
  | Exist _ -> false
  | Dist _ -> true
  | Sure _ -> true
  | Conditioning ({ p; _ } as cond) ->
      (not (List.is_empty (partition_exprs cond))) && p.precise
  | Relational _ -> false

let assertion_of_assertion_tree ?(and_star_simplified : bool = false)
    (p : assertion_tree) : assertion =
  { p; and_star_simplified; precise = compute_is_precise p }

let aoat = assertion_of_assertion_tree

let pure_true =
  Pure { expr = ValB true; tau = TBoolean } |> aoat ~and_star_simplified:true

(** Compute the set of free variables of an assertion *)
let rec fv (p : assertion) : var_set =
  match p.p with
  | Pure b -> fv_expr b
  | And ps | Star ps -> List.map ~f:fv ps |> List.fold ~init:empty ~f:union
  | Exist (x, _t, p) -> remove (fv p) x
  | Dist (a, mu) -> union (fv_expr a) (fv_distribution mu)
  | Sure b -> fv_expr b
  | Conditioning { eta; v; p } -> union (fv_distribution eta) (remove (fv p) v)
  | Relational b -> fv_expr b

(* Substitutions *)

(** Rewrites every expression with [f_expr] and every distribution with
    [f_distr], except under a binder of [oldx] itself, whose body is left alone.
    The traversal shared by {!rename_variable} and {!alpha_rename}. *)
let map_var (oldx : identifier) (f_expr : typed_expr -> typed_expr)
    (f_distr : distribution -> distribution) (p : assertion) : assertion =
  let rec go (p : assertion) =
    (match p.p with
      | Pure b -> Pure (f_expr b)
      | And ps -> And (List.map ~f:go ps)
      | Star ps -> Star (List.map ~f:go ps)
      | Exist (x, tau, p) ->
          Exist (x, tau, if equal_identifier x oldx then p else go p)
      | Dist (ia, mu) -> Dist (f_expr ia, f_distr mu)
      | Sure b -> Sure (f_expr b)
      | Conditioning { eta; v; p } ->
          (* The binder scopes over the body only: eta is still affected. *)
          Conditioning
            {
              eta = f_distr eta;
              v;
              p = (if equal_identifier v oldx then p else go p);
            }
      | Relational ib -> Relational (f_expr ib))
    |> aoat
  in
  go p

(** Renaming of variables in assertions. Every occurrence of [oldx] becomes
    [newx], so this also re-annotates a variable when the two names are the same
    (which is how [Exists_premise] turns an existential into a universal). *)
let rename_variable (oldx : identifier) (newx : annotated_identifier)
    (p : assertion) : assertion =
  map_var oldx (rename_var_expr oldx newx) (rename_var_distribution oldx newx) p

(** [alpha_rename x z] renames [x] to [z], keeping each occurrence's annotation.
    The identity when [x] and [z] are the same name, so a caller that renames a
    binder to a name from [Freevars.fresh_name] need not check whether the name
    actually changed. *)
let alpha_rename (x : identifier) (z : identifier) (p : assertion) : assertion =
  if equal_identifier x z then p
  else map_var x (alpha_rename_expr x z) (alpha_rename_distribution x z) p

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
      | Conditioning { eta; v = v_cond; p } ->
          if equal_identifier v_cond x.id then return p.p
          else
            let%map p' = go p in
            Conditioning { eta; v = v_cond; p = p' }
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
      | Conditioning { eta; v = v_cond; p } ->
          if equal_identifier v_cond x.id then return p.p
          else
            let%map p' = go p in
            Conditioning { eta; v = v_cond; p = p' }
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
    | Conditioning { eta = eta_cond; v = v_cond; p } ->
        if equal_identifier v_cond x.id then return p
        else
          let%bind p' = go p in
          let%map eta_cond = replace_distr_distribution x eta eta_cond in
          Conditioning { eta = eta_cond; v = v_cond; p = p' } |> aoat
  in
  go p
