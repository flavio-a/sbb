(* Utils to work with symbolic expression representing probabilities *)

open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Encode_program_states
open Smt_utils
open Base

(** Produces the name of the variable that represents the probability of a given
    outcome for a named distribution. *)
let get_prob_of_outcome_name (ctx : Z3.context) (mu_name : identifier)
    (tau_output : basic_var_type) (v : value) : Z3.Symbol.symbol =
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_supp = all_support supp in
  if List.mem ~equal:equal_value all_supp v then
    Z3.Symbol.mk_string ctx ("%prob_" ^ mu_name ^ "_" ^ show_value v)
  else
    raise
      (Failure
         "Can't compute the probability of a value that is not in the support")

(** Computes the probability of a given outcome for a given distribution *)
let rec probability_of_outcome (ctx : Z3.context) (mu : distribution)
    (v : value) : Z3.Expr.expr =
  match (mu, v) with
  | BernoulliF p, BooleanV b ->
      let p = mk_real_of_float ctx p in
      prob_of_bernoulli ctx p b
  | BernoulliI x, BooleanV b ->
      let p = Z3.Arithmetic.Real.mk_const_s ctx x.id in
      prob_of_bernoulli ctx p b
  | Uniform n, IntegerV v ->
      if 0 <= v && v < n then
        Z3.Arithmetic.mk_div ctx (z3_1f ctx)
          (mk_real_of_float ctx (Float.of_int n))
      else z3_0f ctx
  | IndepProd (mu1, mu2), PairV (v1, v2) ->
      Z3.Arithmetic.mk_mul ctx
        [ probability_of_outcome ctx mu1 v1; probability_of_outcome ctx mu2 v2 ]
  | Marginal (mu, idx_list), v ->
      probability_of_outcome_marginal ctx mu idx_list v
  | Bind (x, mu, e), v -> probability_of_outcome_bind ctx x mu e v
  | Id { id; tau; idx = _ }, v -> (
      match tau with
      | { var_type = TDistribution tau_output; qualifier = VarUniversal } ->
          Z3.Expr.mk_const ctx
            (get_prob_of_outcome_name ctx id tau_output v)
            (Z3.Arithmetic.Real.mk_sort ctx)
      | { var_type = TBasic _; _ } ->
          raise (Failure "This shouldn't happen if it typechecks")
      | { var_type = TDistribution _; qualifier = _ } ->
          raise
            (Failure
               "Can't compute probability of non-universal distribution \
                variable"))
  | _ ->
      raise
        (Failure
           "Can't compute the probability of a value that is not in the support")

(** The probability that a push-forward [Bind (x, mu, e)] takes value [v].

    Summing over the preimage: [P(v) = Σ_{w ∈ supp(mu)} [e[x := w] = v] · mu(w)]

    Each guard is decided in OCaml first, and only becomes a Z3 [ite] when it
    cannot be. When the body is closed in [x] -- which is the common case, and
    exactly the shape a push-forward match produces -- every guard settles here
    and the result is a plain sum of the [mu(w)] over the preimage, with no
    symbolic guard reaching the solver at all. That matters: this sum has one
    term per element of [supp(mu)], so leaving the guards symbolic would grow
    the encoding fast (see the blow-up recorded in TODO.md). *)
and probability_of_outcome_bind (ctx : Z3.context) (x : identifier)
    (mu : distribution) (e : Ir.Expr_gen.pure_expr) (v : value) : Z3.Expr.expr =
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let terms =
    all_support supp
    |> List.filter_map ~f:(fun w ->
        (* Cannot fail on a Bind built by mk_bind, which checks the binder is
           annotated widely enough for every value of supp(mu). Tagged rather
           than left bare so that a violation names the invariant instead of
           surfacing as an out-of-bounds error from three layers down. *)
        let e_w =
          subst_bind_body x e w
          |> Or_error.tag
               ~tag:
                 "Substituting into a Bind body failed: this Bind violates \
                  binder invariant"
          |> Or_error.ok_exn
        in
        let weight = probability_of_outcome ctx mu w in
        match Ir.Expr_gen.value_of_typed_expr e_w with
        (* Decided here: the term is either mu(w) or nothing at all. Dropping
           it outright is what keeps the sum down to the preimage. *)
        | Some v' -> Option.some_if (equal_value v' v) weight
        (* The body still has free variables, so the guard has to go to Z3. *)
        | None ->
            let guard =
              equal_encoded ctx
                (Encode_expr_gen.encode_pure_expr ctx e_w)
                (encode_program_value ctx v)
            in
            Some (Z3.Boolean.mk_ite ctx guard weight (z3_0f ctx)))
  in
  if List.is_empty terms then z3_0f ctx else Z3.Arithmetic.mk_add ctx terms

and probability_of_outcome_marginal (ctx : Z3.context) (mu : distribution)
    (idx_list : int list) (v : value) : Z3.Expr.expr =
  (* Computes the probability of some value on the marginal of mu *)
  let tau_out = output_type_of_distribution mu in
  let mu_support_flat =
    support_of_finite_distribution mu
    |> Or_error.ok_exn
    (* Flat list of output type of mu *)
    |> flatten_finite_distribution_support
    (* Remove indices in idx_list *)
    |> List.mapi ~f:(fun i supp ->
        if List.mem ~equal:Int.equal idx_list i then None
        else Some (all_support supp))
  in
  let v_flat = flatten_values v in
  (* Replace Nones with values from v_flat, in order *)
  let _, list_of_vals =
    List.fold_map mu_support_flat ~init:v_flat ~f:(fun vs supp ->
        match supp with
        | None -> (List.tl_exn vs, [ List.hd_exn vs ])
        | Some supp -> (vs, supp))
  in
  (* Gets the full cartesian_product *)
  let cartesian_product =
    List.fold_right ~init:[ [] ]
      ~f:(fun new_vals prod ->
        List.bind prod ~f:(fun old_v ->
            List.map new_vals ~f:(fun new_v -> new_v :: old_v)))
      list_of_vals
  in
  (* Maps to probabilities, sum them *)
  let probs_sum =
    cartesian_product
    |> List.map ~f:(pack_values tau_out)
    |> List.map ~f:(fun v -> Option.value_exn v ~message:"shouldn't happen")
    |> List.map ~f:(probability_of_outcome ctx mu)
    |> Z3.Arithmetic.mk_add ctx
  in
  probs_sum

(** Encode equality of mu1 and mu2 (ie. same probability for all values) *)
let encode_distributions_eq (ctx : Z3.context) (mu1 : distribution)
    (mu2 : distribution) : Z3.Expr.expr =
  (* For every value in the support of mu1, add a constraint *)
  all_support (support_of_finite_distribution mu1 |> Or_error.ok_exn)
  |> List.map ~f:(fun v ->
      let p1 = probability_of_outcome ctx mu1 v in
      let p2 = probability_of_outcome ctx mu2 v in
      Z3.Boolean.mk_eq ctx p1 p2)
  |> Z3.Boolean.mk_and ctx
