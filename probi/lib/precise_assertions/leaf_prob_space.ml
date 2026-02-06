(* Probability spaces of leaf precise assertions

   Caveat: we assume that a distribution always have total probability mass 1.
*)

open Prob_space_t
open Atoms_utils
open Ir
open Smtencoding.Encode_expr
open Smtencoding.Symbolic_probabilities
open Base

let mu_pure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)
let mu_sure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)

let probspace_of_precise_leaf (ctx : Z3.context) (pl : precise_assertion_leaf) :
    prob_space =
  match pl with
  | PrecisePure b ->
      let b_encoder accessors = encode_bexpr ctx accessors b in
      {
        atoms = ASFinite 1;
        mk_state_in_atom =
          (fun accessors -> match_atom_singleton (b_encoder accessors));
        mu = mu_pure ctx;
        has_model_constraint = b_encoder;
      }
  | PreciseSure (b, i) ->
      if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
      else
        let b_encoder accessors = encode_bexpr ctx accessors b in
        {
          atoms = ASFinite 1;
          (* I can directly use b as state constraints *)
          mk_state_in_atom =
            (fun accessors -> match_atom_singleton (b_encoder accessors));
          mu = mu_sure ctx;
          has_model_constraint = b_encoder;
        }
  | PreciseDist ((a, i), mu) -> (
      if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
      else
        let has_model_constraint = Fn.const (Z3.Boolean.mk_true ctx) in
        let make_a_equal accessors (e : Z3.Expr.expr) =
          Smtencoding.Encode_expr.encode_typed_aexpr ctx accessors a
          |> fst |> Z3.Boolean.mk_eq ctx e
        in
        match Utils.support_of_finite_distribution mu with
        | Boolean _ ->
            {
              atoms = ASFinite 2;
              mk_state_in_atom =
                (fun accessors ->
                  match_atom_bool (fun b ->
                      make_a_equal accessors (Z3.Boolean.mk_val ctx b)));
              mu =
                match_atom_bool (fun b ->
                    probability_of_outcome ctx mu (Program_states.BooleanV b));
              has_model_constraint;
            }
        | IntegerF vs ->
            let cardinality = List.length vs in
            {
              atoms = ASFinite cardinality;
              mk_state_in_atom =
                (fun accessors ->
                  match_atom_finite cardinality (fun i ->
                      make_a_equal accessors
                        (Z3.Arithmetic.Integer.mk_numeral_i ctx
                           (List.nth_exn vs i))));
              mu =
                match_atom_finite (List.length vs) (fun v ->
                    probability_of_outcome ctx mu
                      (Program_states.IntegerV (List.nth_exn vs v)));
              has_model_constraint;
            })
