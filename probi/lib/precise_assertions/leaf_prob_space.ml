(* Probability spaces of leaf precise assertions

   Caveat: we assume that a distribution always have total probability mass 1.
*)

open Ir.Distribution
open Ir.Expr
open Smtencoding.Smt_utils
open Smtencoding.Encode_expr
open Smtencoding.Encode_program_states
open Smtencoding.Encode_distributions
open Smtencoding.Quantifiers_utils
open Precise_assertion
open Atoms
open Prob_space_t
open Base

let mu_sure : prob_measure = match_atom_singleton smt_1f

(* Given E ~ mu and the atom, produces the value that E should be equal to *)
let make_state_in_atom_dist (e : typed_expr) (mu : distribution) accessors :
    atom -> Smtml.Expr.t =
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let e = encode_typed_expr_accessors accessors e in
  match supp with
  | FSBoolean _ ->
      match_atom_bool (fun b -> equal_encoded e (Scalar (Smtml.Expr.Bool.v b)))
  | FSInteger _ | FSPair _ ->
      let size = size_support supp in
      match_atom_finite size (fun i ->
          let v_rhs = nth_support supp i |> encode_program_value in
          equal_encoded e v_rhs)

(* Note: currently doesn't work for boolean support, work in progress *)
let mu_dist (mu : distribution) : atom -> Smtml.Expr.t =
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let size = size_support supp in
  match_atom_finite size (fun i ->
      probability_of_outcome mu (nth_support supp i))

let has_model_constraint_dist (e : typed_expr) (mu : distribution)
    (prog_vars : Smtml.Expr.t list) accessors : Smtml.Expr.t =
  (* E ~ mu has a model iff, for every value in supp(mu), either its probability
     is 0 or the corresponding atom is non-empty. *)
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let all_supp = all_support supp in
  all_supp
  |> List.map ~f:(fun v ->
      let e = encode_typed_expr_accessors accessors e in
      let v_rhs = encode_program_value v in
      let prob_null = mk_null (probability_of_outcome mu v) in
      let atom_nonempty = equal_encoded e v_rhs in
      Smtml.Expr.Bool.or_ prob_null atom_nonempty |> mk_exists_expr prog_vars)
  |> mk_and_all

let probspace_of_precise_leaf (prog_vars : Smtml.Expr.t list)
    (pl : precise_assertion_leaf) : prob_space =
  match pl with
  | PrecisePure b | PreciseSure b ->
      let b_encoder accessors =
        encode_typed_expr_accessors accessors b |> expect_scalar
      in
      {
        atoms = ASFinite 1;
        mk_state_in_atom = Fn.compose match_atom_singleton b_encoder;
        mu = mu_sure;
        (* This has a model iff b is satisfiable (ie. the atom is not empty) *)
        has_model_constraint =
          (fun accessors -> b_encoder accessors |> mk_exists_expr prog_vars);
      }
  | PreciseDist (a, mu) ->
      let size =
        support_of_finite_distribution mu |> Or_error.ok_exn |> size_support
      in
      {
        atoms = ASFinite size;
        mk_state_in_atom = make_state_in_atom_dist a mu;
        mu = mu_dist mu;
        has_model_constraint = has_model_constraint_dist a mu prog_vars;
      }
