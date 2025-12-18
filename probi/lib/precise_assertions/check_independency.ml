(** Checks if a list of probability spaces are independent *)

open Prob_space_t
open Atoms_utils
open Base

let is_sat (solver : Z3.Solver.solver) : bool =
  match Z3.Solver.check solver [] with
  | SATISFIABLE -> true
  | UNSATISFIABLE -> false
  | UNKNOWN -> raise (Failure "This should fail more gracefully in the future")

(*
  By Lemma 1.9: P1 and P2 are independent iff
      ∀ a1, a2.  a1 ∩ a2 = ∅    =>    mu1(a1) = 0 \/ mu2(a2) = 0
  This generalizes to a list of probability spaces as expected.

  Therefore we check independence as follows.
  + If the list of probability spaces is empty (ie. we're at the end of the
    recursion), we check if the current set of constraints is satisfiable. If it
    is (ie. != ∅) it's good, otherwise the spaces are not independent (because
    the current intersection is = ∅ but all the probabilities are != 0) 
  + Otherwise, let (at', mu') describe the (fixed) choice of past atoms, let
    (at, mu) be the current choice for the current atom, and let at2 range over
    all the choices for future atoms. By induction, we can assume mu'(at') != 0.
    - if mu(at) = 0 then the condition
        ∀ a2. at' ∩ at ∩ a2 = ∅  =>  mu'(at') = 0 \/ mu(at) = 0 \/ mu2(a2) = 0
      is always true, no matter a2. We can therefore continue with the next atom
      of P (no recursion)
    - if mu(at) != 0 then we have to recurse on all choices of future atoms. We
      add the constraint for at to the SMT state and check_independency of the
      rest in the SMT context with the extra constraints for current atom

 *)

(** Check for independence of a list of probability spaces. *)
let are_independent (ctx : Z3.context) (vars : Assertions.Types.variables_types)
    : prob_space list -> bool =
  let solver = Z3.Solver.mk_solver ctx None in
  let state_sort = Smtencoding.Program_states.make_state_sort ctx vars in
  let accessors = Smtencoding.Program_states.get_accessors state_sort in
  let st = Z3.Expr.mk_const_s ctx "st" state_sort in
  let rec go (prob_spaces : prob_space list) : bool =
    match prob_spaces with
    | [] -> is_sat solver
    | prob_space :: prob_spaces' ->
        all_atoms_of prob_space.salg.atoms
        |> List.for_all ~f:(fun at ->
            if Float.( = ) (prob_space.mu at) 0.0 then true
            else (
              Z3.Solver.push solver;
              prob_space.salg.add_state_constraints ctx solver accessors st at;
              let answer = go prob_spaces' in
              Z3.Solver.pop solver 1;
              answer))
  in
  go
