(* Functions to check if a probability space is an extension of another *)

open Prob_space_t
open Atoms_utils
open Base
open Option.Let_syntax

(*
  The definition is (F1, 𝜇1) <= (F2, 𝜇2) iff F1 ⊆ F2 ∧ 𝜇1 = 𝜇2|F1

  Since we use atom-based representation, we have to rephrase them.
  (1)  F1 ⊆ F2      becomes (Lemma 1.6):
      ∀ a2 ∈ F2, ∃! a1 ∈ F1 . a2 ⊆ a1
  (2)  𝜇1 = 𝜇2|F1   becomes:
      ∀ a1 ∈ F1, 𝜇1(a1) = sum_{a2 | a2 ⊆ a1} 𝜇2(a2)
  
  We observe that, since atoms are disjoint, the uniqueness of a1 in condition
      ∀ a2 ∈ F2, ∃! a1 ∈ F1 . a2 ⊆ a1
  is redundant.
*)

(** Precision of the comparison between probabilities *)
let epsilon_prob_comparison = 1.0e-15

(* Checks if p => q is valid.
  
  Validity is checked by unsatisfiability of the negation. Doesn't modify the
  solver (pops the new constraint after use).
*)
let check_imply_valid (ctx : Z3.context) (solver : Z3.Solver.solver)
    (p : Z3.Expr.expr) (q : Z3.Expr.expr) : bool =
  Z3.Solver.push solver;
  Z3.Solver.add solver [ Z3.Boolean.mk_not ctx (Z3.Boolean.mk_implies ctx p q) ];
  let result : bool = Smtencoding.Utils.is_unsat solver in
  Z3.Solver.pop solver 1;
  result

(* Returns a map from atoms of p2 to atoms of p1 corresponding to inclusion.
   If any atom of p2 is not included in an atom of p1, returns None *)
let get_inclusion_map (ctx : Z3.context)
    (vars : Assertions.Types.variables_types) (p1 : prob_space)
    (p2 : prob_space) : (atom * atom) list option =
  let solver = Z3.Solver.mk_solver ctx None in
  let state_sort = Smtencoding.Program_states.make_state_sort ctx vars in
  let accessors = Smtencoding.Program_states.get_accessors state_sort in
  let st = Z3.Expr.mk_const_s ctx "st" state_sort in
  let target_atoms = all_atoms_of p1.salg.atoms in
  let get_containing_atom (at2 : atom) : atom option =
    (* To get the containing atom, it inspects all the atoms a1 ∈ F1 and asks
       the SMT-solver if the implication st ∈ a2 => st ∈ a1 is valid. *)
    let st_in_at2 = p2.salg.make_state_in_atom ctx accessors st at2 in
    List.find target_atoms ~f:(fun at1 ->
        let st_in_at1 = p1.salg.make_state_in_atom ctx accessors st at1 in
        check_imply_valid ctx solver st_in_at2 st_in_at1)
  in
  let pair_with_containing_atom (at2 : atom) : (atom * atom) option =
    get_containing_atom at2 >>= fun at1 -> return (at2, at1)
  in
  let source_atoms = all_atoms_of p2.salg.atoms in
  source_atoms |> List.map ~f:pair_with_containing_atom |> Option.all

(* <= between probability spaces: checks p1 <= p2 *)
let le (ctx : Z3.context) (vars : Assertions.Types.variables_types)
    (p1 : prob_space) (p2 : prob_space) : bool =
  (* If p1 <= p2 then there is a map from atoms of p2 to atoms of p1 *)
  match get_inclusion_map ctx vars p1 p2 with
  | None -> false
  | Some map_2_to_1 ->
      (* For every atom in p1, we compute the sum of probabilities of atoms in
         p2 mapped to it *)
      let combined_probs : (atom, float) Hashtbl.t =
        Hashtbl.group ~growth_allowed:false ~size:(List.length map_2_to_1)
          (module AtomHelpers)
          map_2_to_1
          ~get_key:(fun (_at2, at1) -> at1)
          ~get_data:(fun (at2, _at1) -> p2.mu at2)
          ~combine:Float.( + )
      in
      (* Checks (2) *)
      Hashtbl.to_alist combined_probs
      |> List.for_all ~f:(fun (at1, prob) ->
          let muat1 = p1.mu at1 in
          Float.( < )
            (Float.abs (Float.( - ) muat1 prob))
            epsilon_prob_comparison)
