open Base
open Assertions.Types
open Assertions.Syntax
open Prob_space_t
open Atoms_utils

let sigmaalg_of_pure (_vars : variables_types) (_b : bexpr) : sigma_alg =
  {
    atoms = FiniteS 1;
    add_state_constraints =
      (* TODO: should this just add b as constraint? *)
      (fun _ctx _solver _accessors _st _at -> raise (Failure "Not implemented"));
  }

let sigmaalg_of_dist (vars : variables_types) ((a, i) : indexed_aexpr)
    (mu : distribution) : sigma_alg =
  if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
  else
    let encode_a ctx accessors st =
      fst (Smtencoding.Encode_expr.eval_aexpr ctx accessors st a)
    in
    let add_a_equal ctx solver accessors st (e : Z3.Expr.expr) =
      Z3.Solver.add solver
        [ Z3.Boolean.mk_eq ctx e (encode_a ctx accessors st) ]
    in
    match Assertions.Utils.support_of_distribution vars mu with
    | Boolean _ ->
        {
          atoms = FiniteS 2;
          add_state_constraints =
            (fun ctx solver accessors st ->
              match_atom_bool (fun b ->
                  add_a_equal ctx solver accessors st (Z3.Boolean.mk_val ctx b)));
        }
    | IntegerB vs ->
        let cardinality = List.length vs + 1 in
        {
          atoms = FiniteS cardinality;
          add_state_constraints =
            (fun ctx solver accessors st ->
              match_atom_finite cardinality (fun i ->
                  add_a_equal ctx solver accessors st
                    (Z3.Arithmetic.Integer.mk_numeral_i ctx
                       (match List.nth vs i with
                       | Some v -> v
                       | None -> cardinality - 1))));
        }
    | Integer | Real -> raise (Invalid_argument "Infinite support distribution")

let sigmaalg_of_sure (b : bexpr) (i : int) : sigma_alg =
  if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
  else
    {
      atoms = FiniteS 2;
      (* I can directly add b or not b as state constraints *)
      add_state_constraints =
        (fun ctx solver accessors st ->
          match_atom_bool (fun b' ->
              let b_enc =
                Smtencoding.Encode_expr.eval_bexpr ctx accessors st b
              in
              Z3.Solver.add solver
                [ (if b' then b_enc else Z3.Boolean.mk_not ctx b_enc) ]));
    }

let sigmaalg_of_star (sigma_algs : sigma_alg list) : sigma_alg =
  {
    atoms = ListS (List.map ~f:(fun salg -> salg.atoms) sigma_algs);
    add_state_constraints =
      (fun ctx solver accessort st ->
        match_atom_list
          (List.iter2_exn
             ~f:(fun salgi ai ->
               salgi.add_state_constraints ctx solver accessort st ai)
             sigma_algs));
  }
