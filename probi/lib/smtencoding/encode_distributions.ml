(* Utils to work with symbolic expression representing probabilities *)

open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Smt_utils
open Base

(** Produces the name of the variable that represents the probability of a given
    outcome for a named distribution. *)
let get_prob_of_outcome_name (mu_name : identifier)
    (tau_output : basic_var_type) (v : value) : Smtml.Symbol.t =
  let supp =
    support_of_finite_distribution_type tau_output |> Or_error.ok_exn
  in
  let all_supp = all_support supp in
  if List.mem ~equal:equal_value all_supp v then
    Smtml.Symbol.make_const Smtml.Ty.Ty_real
      ("%prob_" ^ mu_name ^ "_" ^ show_value v)
  else
    raise
      (Failure
         "Can't compute the probability of a value that is not in the support")

(** Computes the probability of a given outcome for a given distribution *)
let rec probability_of_outcome (mu : distribution) (v : value) : Smtml.Expr.t =
  match (mu, v) with
  | BernoulliF p, BooleanV b ->
      let p = mk_real_of_float p in
      prob_of_bernoulli p b
  | BernoulliI x, BooleanV b ->
      let p =
        Smtml.Expr.symbol (Smtml.Symbol.make_const Smtml.Ty.Ty_real x.id)
      in
      prob_of_bernoulli p b
  | Uniform n, IntegerV v ->
      if 0 <= v && v < n then
        Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Div z3_1f
          (mk_real_of_float (Float.of_int n))
      else z3_0f
  | IndepProd (mu1, mu2), PairV (v1, v2) ->
      Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Mul
        (probability_of_outcome mu1 v1)
        (probability_of_outcome mu2 v2)
  | Marginal (mu, idx_list), v -> probability_of_outcome_marginal mu idx_list v
  | Id { id; tau; idx = _ }, v -> (
      match tau with
      | { var_type = TDistribution tau_output; qualifier = VarUniversal } ->
          Smtml.Expr.symbol (get_prob_of_outcome_name id tau_output v)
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

and probability_of_outcome_marginal (mu : distribution) (idx_list : int list)
    (v : value) : Smtml.Expr.t =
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
  let probs =
    cartesian_product
    |> List.map ~f:(pack_values tau_out)
    |> List.map ~f:(fun v -> Option.value_exn v ~message:"shouldn't happen")
    |> List.map ~f:(probability_of_outcome mu)
  in
  match probs with
  | [] -> z3_0f
  | p :: rest ->
      List.fold rest ~init:p ~f:(fun acc p ->
          Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Add acc p)

(** Encode equality of mu1 and mu2 (ie. same probability for all values) *)
let encode_distributions_eq (mu1 : distribution) (mu2 : distribution) :
    Smtml.Expr.t =
  (* For every value in the support of mu1, add a constraint *)
  match
    all_support (support_of_finite_distribution mu1 |> Or_error.ok_exn)
    |> List.map ~f:(fun v ->
        let p1 = probability_of_outcome mu1 v in
        let p2 = probability_of_outcome mu2 v in
        Smtml.Expr.Bool.equal p1 p2)
  with
  | [] -> Smtml.Expr.Bool.true_
  | e :: rest -> List.fold rest ~init:e ~f:Smtml.Expr.Bool.and_
