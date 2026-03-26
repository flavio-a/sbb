(** Syntactic transformations of assertions that preserve the semantics *)

open Types
open Assertions
open Freevars
open Base

(** Lift all existential quantifiers in the current *-conjunct at the top.

    Uses [∃ x . (P(x) * Q) ⊣⊢ (∃ x . P(x)) * Q] if [x ∉ fv(Q)].

    It doesn't lift existentials above ∧ because the biggest advantage of
    lifting them is to make stuff precise. *)
let rec lift_exists_bunch (p : assertion) : assertion =
  let new_names, _, p = lift_exists_one (fv p) p in
  List.fold_right new_names ~init:p ~f:(fun (x, tau_x) p' ->
      Exist (x, tau_x, p') |> aoat)

(* The var_set is set of names already in use. Returns the new variables found,
   the new variables set (that is vars_set + found variables) and the new
   assertion without existentials *)
and lift_exists_one (vars_set : var_set) (p : assertion) :
    var_type definitions * var_set * assertion =
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ | Conditioning _ | And _ ->
      ([], vars_set, p)
  (* | And ps ->
      let new_names, vars_set', ps' =
        List.fold_right ps ~init:([], vars_set, []) ~f:lift_list_folder
      in
      (new_names, vars_set', And ps' |> aoat) *)
  | Star ps ->
      let new_names, vars_set', ps' =
        List.fold_right ps ~init:([], vars_set, []) ~f:lift_list_folder
      in
      (new_names, vars_set', Star ps' |> aoat)
  | Exist (x, tau, p') ->
      List.fold
        [ (x, tau) ]
        ~init:([], vars_set, p')
        ~f:(fun (names, vars_set, p') (x, tau_x) ->
          if Set.mem vars_set x then
            let new_x = fresh_name ~prefix:x vars_set in
            let annotated_new_x =
              {
                id = new_x;
                tau = { var_type = tau_x; qualifier = VarExistential };
                idx = None;
              }
            in
            ( (new_x, tau_x) :: names,
              Set.add vars_set new_x,
              rename_variable x annotated_new_x p' )
          else ((x, tau_x) :: names, Set.add vars_set x, p'))

(* Utility functions for lift_exists_one *)
and lift_list_folder (p : assertion) (names, vars, ps) =
  let new_names, vars', p' = lift_exists_one vars p in
  (new_names @ names, vars', p' :: ps)
