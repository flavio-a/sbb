(** Utilities to replace a variable.

    Conventions:
    - "rename" functions replace a variable with another variables
    - "replace" functions replace a variable with a value (possibly failing if
      types mismatch) *)

open Types
open Program_states
open Expr
open Distribution
open Assertions
open Base
open Base.Or_error.Let_syntax

let rename_var_distribution (oldx : identifier) (newx : annotated_identifier) :
    distribution -> distribution =
  let rec go mu =
    match mu with
    | BernoulliI x ->
        BernoulliI (if equal_identifier x.id oldx then newx else x)
    | Id x -> Id (if equal_identifier x.id oldx then newx else x)
    | IndepProd (mu1, mu2) -> IndepProd (go mu1, go mu2)
    | BernoulliF _ | Uniform _ -> mu
  in
  go

let replace_var_distribution (x : annotated_identifier) (v : value) :
    distribution -> distribution Or_error.t =
  let rec go mu =
    match mu with
    | BernoulliI y ->
        if equal_annotated_identifier x y then
          match v with
          | RealV v -> return (BernoulliF v)
          | _ -> failwith "Shouldn't happen if it typechecks"
        else return mu
    | Id y ->
        if equal_annotated_identifier x y then
          Or_error.error_string "Can't replace a distribution variable"
        else return mu
    | IndepProd (mu1, mu2) ->
        let%bind mu1' = go mu1 in
        let%bind mu2' = go mu2 in
        return (IndepProd (mu1', mu2'))
    | BernoulliF _ | Uniform _ -> return mu
  in
  go

let replace_distr_distribution (x : annotated_identifier) (eta : distribution) :
    distribution -> distribution Or_error.t =
  let rec go (mu : distribution) =
    match mu with
    | BernoulliF _ | BernoulliI _ | Uniform _ -> return mu
    | IndepProd (mu1, mu2) ->
        let%bind mu1 = go mu1 in
        let%bind mu2 = go mu2 in
        IndepProd (mu1, mu2) |> return
    | Id y -> (if equal_annotated_identifier x y then eta else mu) |> return
  in
  go

let rename_var_expr (oldx : identifier) (newx : annotated_identifier) :
    typed_expr -> typed_expr =
  let rec go a =
    match a.expr with
    | Id x ->
        let expr : expr = Id (if equal_identifier x.id oldx then newx else x) in
        { expr; tau = a.tau }
    | ValI _ | ValB _ | ValR _ -> a
    | Unop (op, a1) -> { expr = Unop (op, go a1); tau = a.tau }
    | Binop (op, a1, a2) -> { expr = Binop (op, go a1, go a2); tau = a.tau }
    | TernaryOp (ag, a1, a2) ->
        { expr = TernaryOp (ag, go a1, go a2); tau = a.tau }
    | MarginalEq (mu, idx_list, mu') ->
        {
          expr =
            MarginalEq
              ( rename_var_distribution oldx newx mu,
                idx_list,
                rename_var_distribution oldx newx mu' );
          tau = a.tau;
        }
    | ProbOf (mu, va) ->
        {
          expr = ProbOf (rename_var_distribution oldx newx mu, va);
          tau = a.tau;
        }
  in
  go

let rec typed_expr_of_value (v : value) : typed_expr =
  match v with
  | BooleanV b -> { expr = ValB b; tau = TBoolean }
  | IntegerV n -> { expr = ValI n; tau = TIntegerBounded (n + 1) }
  | RealV x -> { expr = ValR x; tau = TReal }
  | PairV (v1, v2) ->
      let v1 = typed_expr_of_value v1 in
      let v2 = typed_expr_of_value v2 in
      { expr = Binop (Comma, v1, v2); tau = TPair (v1.tau, v2.tau) }

let replace_var_expr (x : annotated_identifier) (v : value) (a : typed_expr) :
    typed_expr Or_error.t =
  let rec go (a : typed_expr) =
    let warp_a_type expr = { expr; tau = a.tau } in
    match a.expr with
    | Id y ->
        if equal_annotated_identifier x y then
          match y.tau with
          | { var_type = TDistribution _; _ } ->
              Or_error.error_string "Can't replace a distribution variable"
          | { var_type = TBasic tau_y; qualifier = _ } -> (
              match (tau_y, v) with
              | TBoolean, BooleanV _ | TInteger, IntegerV _ | TReal, RealV _ ->
                  return (typed_expr_of_value v)
              | TIntegerBounded max, IntegerV n ->
                  if Int.between ~low:0 ~high:(max - 1) n then
                    return (typed_expr_of_value v)
                  else
                    Or_error.errorf
                      "Error in replacement: %d is out of bounds for type %s" n
                      (show_basic_var_type tau_y)
              | _ -> Or_error.error_string "Type mismatch in replacement")
        else return a
    | ValI _ | ValB _ | ValR _ -> return a
    | Unop (op, a1) ->
        let%map a1' = go a1 in
        Unop (op, a1') |> warp_a_type
    | Binop (op, a1, a2) ->
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (Binop (op, a1', a2') |> warp_a_type)
    | TernaryOp (ag, a1, a2) ->
        let%bind ag' = go ag in
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (TernaryOp (ag', a1', a2') |> warp_a_type)
    | MarginalEq (mu, idx_list, mu') ->
        let%bind mu = replace_var_distribution x v mu in
        let%bind mu' = replace_var_distribution x v mu' in
        return (MarginalEq (mu, idx_list, mu') |> warp_a_type)
    | ProbOf (mu, va) ->
        let%bind mu = replace_var_distribution x v mu in
        return (ProbOf (mu, va) |> warp_a_type)
  in
  go a >>| simplify_expr

let replace_distr_expr (x : annotated_identifier) (eta : distribution) :
    typed_expr -> typed_expr Or_error.t =
  let rec go (a : typed_expr) =
    let warp_a_type expr = return { expr; tau = a.tau } in
    match a.expr with
    | Id _ | ValI _ | ValB _ | ValR _ -> return a
    | Unop (op, a1) ->
        let%bind a1 = go a1 in
        Unop (op, a1) |> warp_a_type
    | Binop (op, a1, a2) ->
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        Binop (op, a1, a2) |> warp_a_type
    | TernaryOp (ag, a1, a2) ->
        let%bind ag = go ag in
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        TernaryOp (ag, a1, a2) |> warp_a_type
    | MarginalEq (mu, idxs, mu') ->
        let%bind mu = replace_distr_distribution x eta mu in
        let%bind mu' = replace_distr_distribution x eta mu' in
        MarginalEq (mu, idxs, mu') |> warp_a_type
    | ProbOf (mu, v) ->
        let%bind mu = replace_distr_distribution x eta mu in
        ProbOf (mu, v) |> warp_a_type
  in
  go

(** Renaming of variables *)
let rec rename_variable (oldx : identifier) (newx : annotated_identifier)
    (p : assertion) : assertion =
  let r = rename_variable oldx newx in
  assertion_of_assertion_tree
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

let replace_distr (x : annotated_identifier) (eta : distribution)
    (p : assertion) : assertion Or_error.t =
  let%bind () =
    Result.ok_if_true
      (equal_var_type x.tau.var_type
         (TDistribution (output_type_of_distribution eta)))
      ~error:
        (Error.createf
           "Can't replace non-distribution variable %s with a distribution" x.id)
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
