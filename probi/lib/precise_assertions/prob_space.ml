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
open Base
open Base.Option.Let_syntax

let mu_pure (p : float) (at : atom) : float =
  if equal_atom at (Base 0) then p else raise invalid_atom

let mu_dist (vars : Types.variables_types) (_ai : Syntax.indexed_aexpr)
    (mu : Syntax.distribution) (at : atom) : float =
  let support = Utils.support_of_distribution vars mu in
  match support with
  | Boolean _ ->
      match_atom_bool
        (fun b -> Utils.probability_of_outcome mu (Program_states.BooleanV b))
        at
  | IntegerB vs -> (
      let len = List.length vs in
      match at with
      | Base v ->
          if v = len then 0.0
          else if v < len then
            Utils.probability_of_outcome mu
              (Program_states.IntegerV (List.nth_exn vs v))
          else raise invalid_atom
      | _ -> raise invalid_atom)
  | Integer | Real -> raise (Invalid_argument "Infinite support distribution")

let mu_sure : prob_measure = match_atom_bool (fun b -> if b then 1.0 else 0.0)

let mu_star (probspaces : prob_space list) (at : atom) : float =
  match at with
  | List ats ->
      if List.length ats <> List.length probspaces then raise invalid_atom
      else
        List.map2_exn ~f:(fun at ps -> ps.mu at) ats probspaces
        |> List.fold_left ~f:Stdlib.( *. ) ~init:1.0
  | _ -> raise invalid_atom

let rec probspace_of_precise_assertion (ctx : Z3.context)
    (vars : Types.variables_types) (qualifier : string)
    (p : Solver.Solver_assertions.assertion) : resource =
  match p.p with
  | Pure b ->
      return
        {
          salg = sigmaalg_of_pure vars b;
          mu = mu_pure (raise (Failure "Not implemented"));
        }
  | Dist (ai, mu) -> (
      let salg = sigmaalg_of_dist vars ai mu in
      match salg.atoms with
      | FiniteS _ -> return { salg; mu = mu_dist vars ai mu }
      | _ ->
          raise (Match_failure ("This shouldn't happen: prob_space.ml", 64, 8)))
  | Sure (b, i) ->
      let salg = sigmaalg_of_sure b i in
      return { salg; mu = mu_sure }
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
                mu = mu_star probspaces;
              }
          else None)
  | Conditioning _ -> raise (Invalid_argument "Conditioning not supported")
  | Relational _ -> raise (Invalid_argument "Relational not supported")
  | Id _ -> raise (Invalid_argument "formulae identifiers unsupported")
  | And _ -> raise (Invalid_argument "And is not precise")
  | Exist _ -> raise (Invalid_argument "Exist is not precise")
