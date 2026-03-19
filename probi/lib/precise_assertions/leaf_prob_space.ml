(* Probability spaces of leaf precise assertions

   Caveat: we assume that a distribution always have total probability mass 1.
*)

open Ir.Distribution
open Ir.Expr
open Smtencoding.Encode_expr
open Smtencoding.Symbolic_probabilities
open Smtencoding.Quantifiers_utils
open Precise_assertion
open Atoms
open Prob_space_t
open Base

let mu_sure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)

(* Given E ~ mu and the atom, produces the value that E should be equal to *)
let make_state_in_atom_dist (ctx : Z3.context) (e : typed_expr)
    (mu : distribution) accessors : atom -> Z3.Expr.expr =
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let e = encode_typed_expr_accessors ctx accessors e in
  match supp with
  | FSBoolean _ ->
      match_atom_bool (fun b ->
          Z3.Boolean.mk_eq ctx e (Z3.Boolean.mk_val ctx b))
  | FSInteger _ | FSPair _ ->
      let size = size_support supp in
      match_atom_finite size (fun i ->
          let v_rhs =
            nth_support supp i
            |> Smtencoding.Program_states.encode_program_value ctx
            |> fst
          in
          Z3.Boolean.mk_eq ctx e v_rhs)

(* Note: currently doesn't work for boolean support, work in progress *)
let mu_dist (ctx : Z3.context) (mu : distribution) : atom -> Z3.Expr.expr =
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let size = size_support supp in
  match_atom_finite size (fun i ->
      probability_of_outcome ctx mu (nth_support supp i))

let has_model_constraint_dist (ctx : Z3.context) (e : typed_expr)
    (mu : distribution) (prog_vars : Z3.Expr.expr list) accessors : Z3.Expr.expr
    =
  (* E ~ mu has a model iff, for every value in supp(mu), either its probability
     is 0 or the corresponding atom is non-empty. *)
  let supp = support_of_finite_distribution mu |> Or_error.ok_exn in
  let all_supp = all_support supp in
  all_supp
  |> List.map ~f:(fun v ->
      let e = encode_typed_expr_accessors ctx accessors e in
      let v_rhs, _ = Smtencoding.Program_states.encode_program_value ctx v in
      let prob_null = mk_null ctx (probability_of_outcome ctx mu v) in
      let atom_nonempty = Z3.Boolean.mk_eq ctx e v_rhs in
      Z3.Boolean.mk_or ctx [ prob_null; atom_nonempty ]
      |> mk_exists_expr ctx prog_vars)
  |> Z3.Boolean.mk_and ctx

let probspace_of_precise_leaf (ctx : Z3.context) (prog_vars : Z3.Expr.expr list)
    (pl : precise_assertion_leaf) : prob_space =
  match pl with
  | PrecisePure b | PreciseSure b ->
      let b_encoder accessors = encode_typed_expr_accessors ctx accessors b in
      {
        atoms = ASFinite 1;
        mk_state_in_atom = Fn.compose match_atom_singleton b_encoder;
        mu = mu_sure ctx;
        (* This has a model iff b is satisfiable (ie. the atom is not empty) *)
        has_model_constraint =
          (fun accessors -> b_encoder accessors |> mk_exists_expr ctx prog_vars);
      }
  | PreciseDist (a, mu) ->
      let size =
        support_of_finite_distribution mu |> Or_error.ok_exn |> size_support
      in
      {
        atoms = ASFinite size;
        mk_state_in_atom = make_state_in_atom_dist ctx a mu;
        mu = mu_dist ctx mu;
        has_model_constraint = has_model_constraint_dist ctx a mu prog_vars;
      }
