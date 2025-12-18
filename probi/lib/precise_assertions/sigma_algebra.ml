(* σ-algebras of precise assertions.

This file contains utility functions to compute the σ-algebra of a precise
assertion.

For precise assertions we can compute directly the structure of the undelying
minimal σ-algebra. This is useful both to ask queries to the SMT solver
(because everything is first-order) and to do computation in OCaml.

*)

open Base
open Prob_space_t
open Atoms_utils
open Assertions.Types

(* Create the sort of atoms of kind ListS given sorts for the atoms inside the list *)
(* let make_list_sort (ctx : Z3.context) (qualifier : string)
    (sorts : Z3.Sort.sort list) : Z3.Sort.sort =
  let mk_string = Z3.Symbol.mk_string ctx in
  let state_symb = mk_string ("AtomList" ^ qualifier) in
  Z3.Datatype.mk_sort ctx state_symb
    [
      Z3.Datatype.mk_constructor_s ctx ("mkatomlist" ^ qualifier) state_symb
        (List.mapi
           ~f:(fun i _ -> mk_string ("atomlist" ^ qualifier ^ Int.to_string i))
           sorts)
        (List.map ~f:(fun s -> Some s) sorts)
        (List.map ~f:(Fn.const 1) sorts);
    ] *)

let sigmaalg_of_pure (_vars : Assertions.Types.variables_types)
    (_b : Assertions.Syntax.bexpr) : sigma_alg =
  {
    atoms = FiniteS 1;
    (* atoms_sort = Z3.FiniteDomain.mk_sort_s ctx "AtomPure" 1L; *)
    add_state_constraints =
      (* TODO: should this just add b as constraint? *)
      (fun _ctx _solver _accessors _st _at -> raise (Failure "Not implemented"));
  }

let sigmaalg_of_dist (vars : Assertions.Types.variables_types)
    ((a, i) : Assertions.Syntax.indexed_aexpr)
    (mu : Assertions.Syntax.distribution) : sigma_alg =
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
          (* Base 0 is false, Base 1 is true *)
          atoms = FiniteS 2;
          (* atoms_sort = Z3.FiniteDomain.mk_sort_s ctx "AtomDistBool" 2L; *)
          add_state_constraints =
            (fun ctx solver accessors st ->
              match_atom_bool (fun b ->
                  add_a_equal ctx solver accessors st (Z3.Boolean.mk_val ctx b)));
        }
    | IntegerB vs ->
        let cardinality = List.length vs + 1 in
        {
          atoms = FiniteS cardinality;
          (* atoms_sort =
            Z3.FiniteDomain.mk_sort_s ctx
              ("AtomDist" ^ Int.to_string cardinality)
              (Int64.of_int cardinality); *)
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

let sigmaalg_of_sure (_vars : Assertions.Types.variables_types)
    (b : Assertions.Syntax.bexpr) (i : int) : sigma_alg =
  if i <> 1 then raise (Invalid_argument "Relational stuff not supported")
  else
    let encode_b ctx accessors st =
      Smtencoding.Encode_expr.eval_bexpr ctx accessors st b
    in
    let add_b_equal ctx solver accessors st (e : Z3.Expr.expr) =
      Z3.Solver.add solver
        [ Z3.Boolean.mk_eq ctx e (encode_b ctx accessors st) ]
    in
    {
      atoms = FiniteS 2;
      (* atoms_sort = Z3.FiniteDomain.mk_sort_s ctx "AtomSure" 2L; *)
      add_state_constraints =
        (fun ctx solver accessors st ->
          match_atom_bool (fun b ->
              add_b_equal ctx solver accessors st (Z3.Boolean.mk_val ctx b)));
    }

let sigmaalg_of_star (_vars : Assertions.Types.variables_types)
    (sigma_algs : sigma_alg list) : sigma_alg =
  {
    atoms = ListS (List.map ~f:(fun salg -> salg.atoms) sigma_algs);
    (* atoms_sort =
      make_list_sort ctx qualifier
        (List.map ~f:(fun salg -> salg.atoms_sort) sigma_algs); *)
    add_state_constraints =
      (fun ctx solver accessort st ->
        match_atom_list
          (List.iter2_exn
             ~f:(fun salgi ai ->
               salgi.add_state_constraints ctx solver accessort st ai)
             sigma_algs));
  }

(* As a side effect, this function adds the required assertions to the ctx, as
   well as returning an OCaml representation of the σ-algebra.
*)
let rec sigmaalg_of_assertion (ctx : Z3.context)
    (vars : Assertions.Types.variables_types) (qualifier : string)
    (p : Solver.Solver_assertions.assertion) : sigma_alg =
  match p.p with
  | Pure _b -> sigmaalg_of_pure vars _b
  | Dist (ai, mu) -> sigmaalg_of_dist vars ai mu
  | Sure (b, i) -> sigmaalg_of_sure vars b i
  | Star ps ->
      let sigma_algs =
        List.map ~f:(sigmaalg_of_assertion ctx vars (qualifier ^ "*")) ps
      in
      sigmaalg_of_star vars sigma_algs
  | Conditioning _ -> raise (Invalid_argument "Conditioning not supported")
  | Relational _ -> raise (Invalid_argument "Relational not supported")
  | Id _ -> raise (Invalid_argument "formulae identifiers unsupported")
  | And _ -> raise (Invalid_argument "And is not precise")
  | Exist _ -> raise (Invalid_argument "Exist is not precise")
