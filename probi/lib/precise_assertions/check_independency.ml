(** Checks if a list of probability spaces are independent *)

open Ir.Types
open Smtencoding.Symbolic_probabilities
open Prob_space_t
open Atoms_utils
open Base

(*
  By Lemma 1.10: P1 and P2 are independent iff
      ∀ a1, a2.  a1 ∩ a2 = ∅    =>    𝜇1(a1) = 0 \/ 𝜇2(a2) = 0
  This generalizes to a list of probability spaces as expected.

  Therefore we check independence as follows.
  + If the list of probability spaces is empty (ie. we're at the end of the
    recursion), we check if the current set of constraints is satisfiable. If it
    is (ie. != ∅) it's good, otherwise the spaces are not independent (because
    the current intersection is = ∅ but all the probabilities are != 0)
  + Otherwise, let (at', 𝜇') describe the (fixed) choice of past atoms, let
    (at, 𝜇) be the current choice for the current atom, and let at2 range over
    all the choices for future atoms. By induction, we can assume 𝜇'(at') != 0.
    - if 𝜇(at) = 0 then the condition
        ∀ a2. at' ∩ at ∩ a2 = ∅  =>  𝜇'(at') = 0 \/ 𝜇(at) = 0 \/ 𝜇2(a2) = 0
      is always true, no matter a2. We can therefore continue with the next atom
      of P (no recursion)
    - if 𝜇(at) != 0 then we have to recurse on all choices of future atoms. We
      add the constraint for at to the SMT state and check_independency of the
      rest in the SMT context with the extra constraints for current atom

 *)

(** Check for independence of a list of probability spaces. *)
let are_independent (ctx : Z3.context) (vars : variables_types) :
    prob_space list -> bool =
  let solver = Z3.Solver.mk_solver ctx None in
  let state_sort = Smtencoding.Program_states.make_state_sort ctx vars in
  let st = Z3.Expr.mk_const_s ctx "st" state_sort in
  let accessors = Smtencoding.Program_states.get_accessors state_sort st in
  let rec go (prob_spaces : prob_space list) : bool =
    match prob_spaces with
    | [] -> Smtencoding.Utils.is_sat solver []
    | prob_space :: prob_spaces' ->
        all_atoms_of prob_space.salg.atoms
        |> List.for_all ~f:(fun at ->
            if
              Smtencoding.Symbolic_probabilities.equal_0_expr_forall ctx vars
                (prob_space.mu at)
            then true
            else (
              Z3.Solver.push solver;
              Sigma_algebra.add_state_constraints ctx solver accessors
                prob_space at;
              let answer = go prob_spaces' in
              Z3.Solver.pop solver 1;
              answer))
  in
  go

(** Encode independence of (leaf) probability spaces in a Z3 expression. *)
let encode_independency (ctx : Z3.context) (vars : variables_types)
    (prob_spaces : leaf_prob_space list) : Z3.Expr.expr =
  (* Special case: we only check independency if there's at least two leaves *)
  if List.length prob_spaces < 2 then Z3.Boolean.mk_true ctx
  else
    let state_sort = Smtencoding.Program_states.make_state_sort ctx vars in
    let u_state_vars, u_accessors =
      Smtencoding.Program_states.make_split_accessors ctx state_sort
    in
    let atom_set =
      ASList (List.map ~f:(fun (salg, _) -> salg.atoms) prob_spaces)
    in
    let make_single_atom_constraint : atom -> Z3.Expr.expr =
      match_atom_list (fun ats ->
          ats
          |> List.mapi ~f:(fun i at_i ->
              let salg_i, mu_i = List.nth_exn prob_spaces i in
              let mu_at_i_eq_0 = Z3.Boolean.mk_eq ctx (mu_i at_i) (z3_0f ctx) in
              let sigma_in_at_i =
                salg_i.make_state_in_atom ctx u_accessors at_i
              in
              (mu_at_i_eq_0, sigma_in_at_i))
          |> List.unzip
          |> fun (mu_0s, in_at_is) ->
          let univ_notin =
            Z3.Quantifier.expr_of_quantifier
              (Z3.Quantifier.mk_exists_const ctx u_state_vars
                 (Z3.Boolean.mk_and ctx in_at_is)
                 None [] [] None None)
          in
          Z3.Boolean.mk_or ctx (univ_notin :: mu_0s))
    in
    atom_set |> all_atoms_of
    |> List.map ~f:make_single_atom_constraint
    |> Z3.Boolean.mk_and ctx
