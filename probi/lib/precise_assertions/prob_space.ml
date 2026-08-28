(** Probability spaces of precise assertions

    This file contains utility functions to compute the minimal probability
    space of a precise assertion.

    There are two main catches here. First, we can compute directly the minimal
    probability space of precise assertions. Second, for precise assertions we
    can check entailment by comparing the minimal models only (P ⊢ Q iff F_Q <=
    F_P, where F_P/F_Q are the minimal models of P/Q respectively). *)

open Ir.Types
open Ir.Distribution
open Ir.Program_states
open Smtencoding.Smt_utils
open Smtencoding.Encode_program_states
open Smtencoding.Encode_distributions
open Smtencoding.Quantifiers_utils
open Atoms
open Prob_space_t
open Precise_assertion
open Leaf_prob_space
open Base

let mu_null_wrapper (mu : prob_measure) (at : atom) : Smtml.Expr.t =
  if equal_atom at AtNull then smt_0f else mu at

let probspace_of_star (vars : variables_environment)
    (pls : precise_assertion_leaf list) : prob_space =
  let accessors_e_vars, e_prog_vars =
    make_vars_accessors ~prefix:"_e_st_" vars
  in
  let pspaces : prob_space list =
    List.map ~f:(probspace_of_precise_leaf e_prog_vars) pls
  in
  let len = List.length pspaces in
  let atoms = ASList (List.map ~f:(fun pspace -> pspace.atoms) pspaces) in
  let mk_state_in_atom accessors =
    match_atom_list len (fun ats ->
        ats
        |> List.map2_exn pspaces ~f:(fun pspace ->
            pspace.mk_state_in_atom accessors)
        |> mk_and_all)
  in
  let mu =
    match_atom_list len (fun ats ->
        List.map2_exn ~f:(fun pspace -> pspace.mu) pspaces ats |> function
        | [] -> smt_1f
        | e :: rest ->
            List.fold rest ~init:e ~f:(fun acc e ->
                Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Mul acc e)
            |> smt_simplify_prob_expr)
  in
  let has_model_constraint accessors =
    (* Overwrite accessors in are_indep_constraint for program variables only *)
    let accessors' = update_st_vars_accessors vars accessors accessors_e_vars in
    mk_and_all
      (Check_independency.are_indep_constraint accessors' e_prog_vars pspaces
      :: List.map pspaces ~f:(fun pspace ->
          pspace.has_model_constraint accessors' |> mk_exists_expr e_prog_vars)
      )
    |> smt_simplify_bexpr_expr
  in
  { atoms; mk_state_in_atom; mu; has_model_constraint }

let mu_cond (eta : distribution)
    (probspaces_p : (value, prob_space) List.Assoc.t) : prob_measure =
  match_atom_pair (fun v at ->
      let mu_p : prob_measure =
        (List.Assoc.find_exn probspaces_p ~equal:equal_value v).mu
      in
      let eta_factor : Smtml.Expr.t = probability_of_outcome eta v in
      Smtml.Expr.binop Smtml.Ty.Ty_real Smtml.Ty.Binop.Mul (mu_p at) eta_factor
      |> smt_simplify_prob_expr)

(* Conditioning has a model if, for every value v, (η(v) > 0) => has_model(P(v)) *)
let has_model_constraint_cond (eta : distribution)
    (prob_spaces : (value, prob_space) Base.List.Assoc.t) accessors :
    Smtml.Expr.t =
  prob_spaces
  |> List.map ~f:(fun (v, prob_space) ->
      let eta_v_nonnull =
        mk_nonnull (probability_of_outcome eta v) |> smt_simplify_bexpr_expr
      in
      Smtml.Expr.Bool.implies eta_v_nonnull
        (prob_space.has_model_constraint accessors))
  |> mk_and_all

let probspace_of_precise_assertion (vars : variables_environment) :
    precise_assertion -> prob_space =
  let rec iterate_conds ({ conds; ps = pls } : precise_assertion) : prob_space =
    match conds with
    | [] -> probspace_of_star vars pls
    | (eta, v_name) :: conds' ->
        let support_of_eta =
          support_of_finite_distribution eta |> Or_error.ok_exn
        in
        let pp_inner = { conds = conds'; ps = pls } in
        let v_var : annotated_identifier =
          {
            id = v_name;
            tau =
              {
                var_type = TBasic (output_type_of_distribution eta);
                qualifier = VarConditioning;
              };
            idx = None;
          }
        in
        all_support support_of_eta
        |> List.map ~f:(fun v ->
            ( v,
              replace_var_precise v_var v pp_inner
              |> Or_error.ok_exn |> iterate_conds ))
        |> fun all_pspaces ->
        {
          atoms =
            ASPair
              ( support_of_eta,
                List.Assoc.map all_pspaces ~f:(fun pspace -> pspace.atoms) );
          mk_state_in_atom =
            (fun accessors ->
              match_atom_pair (fun v at ->
                  (List.Assoc.find_exn all_pspaces v ~equal:equal_value)
                    .mk_state_in_atom accessors at));
          mu = mu_cond eta all_pspaces;
          has_model_constraint = has_model_constraint_cond eta all_pspaces;
        }
  in
  iterate_conds
