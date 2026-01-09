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
open Assertions
open Smtencoding.Symbolic_probabilities
open Base
open Base.Option.Let_syntax

let mu_null_wrapper (ctx : Z3.context) (mu : prob_measure) (at : atom) :
    Z3.Expr.expr =
  if equal_atom at Null then z3_0f ctx else mu at

let mu_pure (_ctx : Z3.context) (p : Z3.Expr.expr) (at : atom) : Z3.Expr.expr =
  if equal_atom at (Base 0) then p else raise invalid_atom

let mu_dist (ctx : Z3.context) (vars : Types.variables_types)
    (_ai : Syntax.indexed_aexpr) (mu : Syntax.distribution) (at : atom) :
    Z3.Expr.expr =
  let support = Utils.support_of_distribution vars mu in
  match support with
  | Boolean _ ->
      match_atom_bool
        (fun b ->
          probability_of_outcome ctx vars mu (Program_states.BooleanV b))
        at
  | IntegerB vs -> (
      let len = List.length vs in
      match at with
      | Base v ->
          if v = len then z3_0f ctx
          else if v < len then
            probability_of_outcome ctx vars mu
              (Program_states.IntegerV (List.nth_exn vs v))
          else raise invalid_atom
      | _ -> raise invalid_atom)
  | Integer | Real -> raise (Invalid_argument "Infinite support distribution")

let mu_sure (ctx : Z3.context) : prob_measure =
  match_atom_bool (fun b -> if b then z3_1f ctx else z3_0f ctx)

let mu_star (ctx : Z3.context) (probspaces : prob_space list) (at : atom) :
    Z3.Expr.expr =
  match at with
  | List ats ->
      if List.length ats <> List.length probspaces then raise invalid_atom
      else
        List.map2_exn ~f:(fun at ps -> ps.mu at) ats probspaces
        |> Z3.Arithmetic.mk_mul ctx |> z3_simplify_expr
  | _ -> raise invalid_atom

let rec probspace_of_precise_assertion (ctx : Z3.context)
    (vars : Types.variables_types) (qualifier : string)
    (p : Solver.Solver_assertions_t.assertion) : resource =
  match p.p with
  | Pure b ->
      return
        {
          salg = sigmaalg_of_pure vars b;
          mu =
            mu_pure ctx (raise (Failure "Not implemented"))
            |> mu_null_wrapper ctx;
        }
  | Dist (ai, mu) -> (
      let salg = sigmaalg_of_dist vars ai mu in
      match salg.atoms with
      | FiniteS _ ->
          return { salg; mu = mu_dist ctx vars ai mu |> mu_null_wrapper ctx }
      | _ ->
          raise (Match_failure ("This shouldn't happen: prob_space.ml", 64, 8)))
  | Sure (b, i) ->
      let salg = sigmaalg_of_sure b i in
      return { salg; mu = mu_sure ctx |> mu_null_wrapper ctx }
  | Star ps -> (
      match
        ps
        |> List.map
             ~f:(probspace_of_precise_assertion ctx vars (qualifier ^ "*"))
        |> Option.all
      with
      | None -> None
      | Some probspaces ->
          if Check_independency.are_independent ctx vars probspaces then
            return
              {
                salg =
                  probspaces
                  |> List.map ~f:(fun ps -> ps.salg)
                  |> sigmaalg_of_star;
                mu = mu_star ctx probspaces |> mu_null_wrapper ctx;
              }
          else None)
  | Conditioning _ -> raise (Invalid_argument "Conditioning not supported")
  | Relational _ -> raise (Invalid_argument "Relational not supported")
  | Id _ -> raise (Invalid_argument "formulae identifiers unsupported")
  | And _ -> raise (Invalid_argument "And is not precise")
  | Exist _ -> raise (Invalid_argument "Exist is not precise")
