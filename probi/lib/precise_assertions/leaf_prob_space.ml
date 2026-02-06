(* Probability spaces of leaf precise assertions

   Caveat: we assume that a distribution always have total probability mass 1.
*)

open Prob_space_t
open Atoms_utils
open Ir
open Smtencoding.Encode_expr
open Smtencoding.Symbolic_probabilities
open Smtencoding.Quantifiers_utils
open Base

let mu_pure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)
let mu_sure (ctx : Z3.context) : prob_measure = match_atom_singleton (z3_1f ctx)

let probspace_of_precise_leaf (ctx : Z3.context) (prog_vars : Z3.Expr.expr list)
    (pl : precise_assertion_leaf) : prob_space =
  match pl with
  | PrecisePure b ->
      let b_encoder accessors = encode_bexpr ctx accessors b in
      {
        atoms = ASFinite 1;
        mk_state_in_atom = Fn.compose match_atom_singleton b_encoder;
        mu = mu_pure ctx;
        (* This has a model iff b is satisfiable (ie. the atom is not empty) *)
        has_model_constraint =
          (fun accessors -> b_encoder accessors |> mk_exists_expr ctx prog_vars);
      }
  | PreciseSure (b, i) ->
      if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
      else
        let b_encoder accessors = encode_bexpr ctx accessors b in
        {
          atoms = ASFinite 1;
          mk_state_in_atom = Fn.compose match_atom_singleton b_encoder;
          mu = mu_sure ctx;
          (* Same as Pure *)
          has_model_constraint =
            (fun accessors ->
              b_encoder accessors |> mk_exists_expr ctx prog_vars);
        }
  | PreciseDist ((a, i), mu) -> (
      if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
      else
        (* E ~ mu has a model iff, for every value in supp(mu), either its
           probability is 0 or the corresponding atom is non-empty. *)
        let make_a_equal accessors (e : Z3.Expr.expr) : Z3.Expr.expr =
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
              has_model_constraint =
                (fun accessors ->
                  (* Encode the two constraints *)
                  [ false; true ]
                  |> List.map ~f:(fun b ->
                      let prob_null =
                        mk_null ctx
                          (probability_of_outcome ctx mu
                             (Program_states.BooleanV b))
                      in
                      let atom_nonempty =
                        make_a_equal accessors (Z3.Boolean.mk_val ctx b)
                      in
                      Z3.Boolean.mk_or ctx [ prob_null; atom_nonempty ]
                      |> mk_exists_expr ctx prog_vars)
                  |> Z3.Boolean.mk_and ctx);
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
              has_model_constraint =
                (fun accessors ->
                  (* Encode the two constraints *)
                  vs
                  |> List.map ~f:(fun v ->
                      let prob_null =
                        mk_null ctx
                          (probability_of_outcome ctx mu
                             (Program_states.IntegerV v))
                      in
                      let atom_nonempty =
                        make_a_equal accessors
                          (Z3.Arithmetic.Integer.mk_numeral_i ctx v)
                      in
                      Z3.Boolean.mk_or ctx [ prob_null; atom_nonempty ]
                      |> mk_exists_expr ctx prog_vars)
                  |> Z3.Boolean.mk_and ctx);
            })
