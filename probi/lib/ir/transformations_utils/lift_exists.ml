(** Syntactic transformations of assertions that preserve the semantics *)

open Types
open Assertions
open Freevars
open Base

(** Lift all existential quantifiers in the current *-conjunct at the top.

    Uses [∃ x . (P(x) * Q) ⊣⊢ (∃ x . P(x)) * Q] if [x ∉ fv(Q)].

    By default, it doesn't lift existentials above ∧ because the biggest
    advantage of lifting them is to make stuff precise. *)
let rec lift_exists_bunch ?(lift_above_and : bool = false) (p : assertion) :
    assertion =
  let new_names, _, p = lift_exists_one ~lift_above_and (fv p) p in
  List.fold_right new_names ~init:p ~f:(fun (x, tau_x) p' ->
      Exist (x, tau_x, p') |> aoat)

(* The var_set is set of names already in use. Returns the new variables found,
   the new variables set (that is vars_set + found variables) and the new
   assertion without existentials *)
and lift_exists_one ~(lift_above_and : bool) (vars_set : var_set)
    (p : assertion) : var_type definitions * var_set * assertion =
  let lift_list_fold =
    List.fold_right ~init:([], vars_set, [])
      ~f:(lift_list_folder ~lift_above_and)
  in
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ | Conditioning _ -> ([], vars_set, p)
  | And ps ->
      if lift_above_and then
        let new_names, vars_set', ps' = lift_list_fold ps in
        (new_names, vars_set', And ps' |> aoat)
      else ([], vars_set, p)
  | Star ps ->
      let new_names, vars_set', ps' = lift_list_fold ps in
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
and lift_list_folder ~lift_above_and (p : assertion) (names, vars, ps) =
  let new_names, vars', p' = lift_exists_one ~lift_above_and vars p in
  (new_names @ names, vars', p' :: ps)
