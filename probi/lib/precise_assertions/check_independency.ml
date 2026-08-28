(** Checks if a list of probability spaces are independent *)

open Smtencoding.Smt_utils
open Smtencoding.Quantifiers_utils
open Atoms
open Prob_space_t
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

(** Encode independence of probability spaces in an SMT expression. *)
let are_indep_constraint accessors (e_st_vars : Smtml.Expr.t list)
    (prob_spaces : prob_space list) : Smtml.Expr.t =
  (* Special case: we only check independency if there's at least two leaves *)
  if List.length prob_spaces < 2 then Smtml.Expr.Bool.true_
  else
    let atom_set =
      ASList (List.map ~f:(fun { atoms; _ } -> atoms) prob_spaces)
    in
    let make_single_atom_constraint : atom -> Smtml.Expr.t =
      match_atom_list (List.length prob_spaces) (fun ats ->
          ats
          |> List.mapi ~f:(fun i at_i ->
              let { mk_state_in_atom = mk_state_in_atom_i; mu = mu_i; _ } =
                List.nth_exn prob_spaces i
              in
              let mu_at_i_eq_0 = mk_null (mu_i at_i) in
              let sigma_in_at_i = mk_state_in_atom_i accessors at_i in
              (mu_at_i_eq_0, sigma_in_at_i))
          |> List.unzip
          |> fun (mu_0s, in_at_is) ->
          let exists_notin = mk_exists_expr e_st_vars (mk_and_all in_at_is) in
          mk_or_all (exists_notin :: mu_0s))
    in
    atom_set |> all_atoms_of
    |> List.map ~f:make_single_atom_constraint
    |> mk_and_all
