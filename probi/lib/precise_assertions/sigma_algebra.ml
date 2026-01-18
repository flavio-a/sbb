open Assertions.Types
open Assertions.Syntax
open Assertions.Program_states
open Prob_space_t
open Atoms_utils
open Base

let add_state_constraints (ctx : Z3.context) (solver : Z3.Solver.solver)
    (accessors : Smtencoding.Program_states.accessors_association)
    (st : Z3.Expr.expr) (pspace : prob_space) (at : atom) : unit =
  Z3.Solver.add solver [ pspace.salg.make_state_in_atom ctx accessors st at ]

let sigmaalg_of_pure (_vars : variables_types) (_b : bexpr) : sigma_alg =
  {
    atoms = FiniteS 1;
    make_state_in_atom =
      (* TODO: should this just add b as constraint? *)
      (fun _ctx _accessors _st _at -> raise (Failure "Not implemented"));
  }

let sigmaalg_of_dist (_vars : variables_types) ((a, i) : indexed_aexpr)
    (mu : distribution) : sigma_alg =
  if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
  else
    let make_a_equal ctx accessors st (e : Z3.Expr.expr) =
      Smtencoding.Encode_expr.encode_aexpr ctx accessors st a
      |> fst |> Z3.Boolean.mk_eq ctx e
    in
    match Assertions.Utils.support_of_finite_distribution mu with
    | Boolean _ ->
        {
          atoms = FiniteS 2;
          make_state_in_atom =
            (fun ctx accessors st ->
              match_atom_bool (fun b ->
                  make_a_equal ctx accessors st (Z3.Boolean.mk_val ctx b)));
        }
    | IntegerF vs ->
        let cardinality = List.length vs + 1 in
        {
          atoms = FiniteS cardinality;
          make_state_in_atom =
            (fun ctx accessors st ->
              match_atom_finite cardinality (fun i ->
                  make_a_equal ctx accessors st
                    (Z3.Arithmetic.Integer.mk_numeral_i ctx
                       (match List.nth vs i with
                       | Some v -> v
                       | None -> cardinality - 1))));
        }

let sigmaalg_of_sure (b : bexpr) (i : int) : sigma_alg =
  if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
  else
    {
      atoms = FiniteS 2;
      (* I can directly use b/not b as state constraints *)
      make_state_in_atom =
        (fun ctx accessors st ->
          match_atom_bool (fun b' ->
              let b_enc =
                Smtencoding.Encode_expr.encode_bexpr ctx accessors st b
              in
              if b' then b_enc else Z3.Boolean.mk_not ctx b_enc));
    }

let sigmaalg_of_star (sigma_algs : sigma_alg list) : sigma_alg =
  {
    atoms = ListS (List.map ~f:(fun salg -> salg.atoms) sigma_algs);
    make_state_in_atom =
      (fun ctx accessort st ->
        match_atom_list (fun ats ->
            ats
            |> List.map2_exn
                 ~f:(fun salgi ai ->
                   salgi.make_state_in_atom ctx accessort st ai)
                 sigma_algs
            |> Z3.Boolean.mk_and ctx));
  }

(* The associative list of sigma algebras should match the support of eta *)
let sigmaalg_of_cond (eta : Assertions.Syntax.distribution)
    (sigma_algs_p : (value, sigma_alg) List.Assoc.t) : sigma_alg =
  {
    atoms =
      PairS
        ( Assertions.Utils.support_of_finite_distribution eta,
          List.Assoc.map sigma_algs_p ~f:(fun sa -> sa.atoms) );
    make_state_in_atom =
      (fun ctx accessors st ->
        match_atom_pair (fun v at ->
            (List.Assoc.find_exn sigma_algs_p v ~equal:equal_value)
              .make_state_in_atom ctx accessors st at));
  }
