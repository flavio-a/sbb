(* Probability spaces of precise assertions

This file contains utility functions to compute the minimal probability space of
a precise assertion.

There are two main catches here.
First, we can compute directly the minimal probability space of precise
assertions.
Second, for precise assertions we can check entailment by comparing the minimal
models only (P |- Q iff F_Q <= F_P, where F_P/F_Q are the minimal models of P/Q
respectively).

*)

open Sigma_algebra
open Prob_space_t
open Atoms_utils
open Smtencoding.Symbolic_probabilities
open Ir
open Ir.Types
open Ir.Program_states
open Base
open Base.Option.Let_syntax

let mu_null_wrapper (ctx : Z3.context) (mu : prob_measure) (at : atom) :
    Z3.Expr.expr =
  if equal_atom at AtNull then z3_0f ctx else mu at

let mu_pure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)

let mu_dist (ctx : Z3.context) (_ai : Expr.indexed_aexpr)
    (mu : Expr.distribution) : prob_measure =
  let support = Utils.support_of_finite_distribution mu in
  match support with
  | Boolean _ ->
      match_atom_bool (fun b ->
          probability_of_outcome ctx mu (Program_states.BooleanV b))
  | IntegerF vs ->
      match_atom_finite (List.length vs) (fun v ->
          probability_of_outcome ctx mu
            (Program_states.IntegerV (List.nth_exn vs v)))

let mu_sure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)

let mu_star (ctx : Z3.context) (probspaces : prob_space list) (at : atom) :
    Z3.Expr.expr =
  match at with
  | AtList ats ->
      if List.length ats <> List.length probspaces then raise invalid_atom
      else
        List.map2_exn ~f:(fun at ps -> ps.mu at) ats probspaces
        |> Z3.Arithmetic.mk_mul ctx |> z3_simplify_expr
  | _ -> raise invalid_atom

let mu_cond (ctx : Z3.context) (eta : Expr.distribution)
    (probspaces_p : (value, prob_space) List.Assoc.t) : prob_measure =
  match_atom_pair (fun v at ->
      let mu_p : prob_measure =
        (List.Assoc.find_exn probspaces_p ~equal:equal_value v).mu
      in
      let eta_factor : Z3.Expr.expr = probability_of_outcome ctx eta v in
      Z3.Arithmetic.mk_mul ctx [ mu_p at; eta_factor ] |> z3_simplify_expr)

let probspace_of_precise_leaf (ctx : Z3.context) (vars : Types.variables_types)
    (pl : precise_assertion_leaf) : resource =
  match pl with
  | PrecisePure b -> return { salg = sigmaalg_of_pure b; mu = mu_pure ctx }
  | PreciseDist (ai, mu) ->
      return { salg = sigmaalg_of_dist vars ai mu; mu = mu_dist ctx ai mu }
  | PreciseSure (b, i) ->
      return { salg = sigmaalg_of_sure b i; mu = mu_sure ctx }

let probspace_of_star (ctx : Z3.context) (vars : Types.variables_types)
    (pls : precise_assertion_leaf list) : resource =
  pls |> List.map ~f:(probspace_of_precise_leaf ctx vars) |> Option.all
  >>= fun pspaces ->
  if Check_independency.are_independent ctx vars pspaces then
    let sigma_algs = List.map pspaces ~f:(fun pspace -> pspace.salg) in
    return { mu = mu_star ctx pspaces; salg = sigmaalg_of_star sigma_algs }
  else None

let probspace_of_precise_assertion (ctx : Z3.context)
    (vars : Types.variables_types) ({ conds; ps } : precise_assertion) :
    resource =
  let rec iterate_conds (conds : (Expr.distribution * identifier) list) pls :
      resource =
    match conds with
    | [] -> probspace_of_star ctx vars pls
    | (eta, v_name) :: conds ->
        let pp_inner = { conds; ps = pls } in
        Utils.all_support (Utils.support_of_finite_distribution eta)
        |> List.map ~f:(fun v ->
            let v_var : Types.annotated_identifier =
              {
                id = v_name;
                tau =
                  {
                    var_type = TBasic (Utils.output_type_of_distribution eta);
                    qualifier = VarConditioning;
                  };
              }
            in
            let { conds = new_conds; ps = new_pls } =
              Make_precise_assertion.replace_variable pp_inner v_var v
              |> Or_error.ok_exn
            in
            iterate_conds new_conds new_pls >>| fun ps -> (v, ps))
        |> Option.all
        >>| fun all_prob_spaces ->
        let salg =
          sigmaalg_of_cond eta
            (List.Assoc.map all_prob_spaces ~f:(fun ps -> ps.salg))
        in
        { salg; mu = mu_cond ctx eta all_prob_spaces }
  in
  iterate_conds conds ps
