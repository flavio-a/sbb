open Ir.Types
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

(* (∃ x . P) ⊢ Q   iff    ∀ x. (P ⊢ Q)     under suitable α-conversion.  *)
let exists_premise_once ({ prog_vars; lambda; gamma; p; q } : goal) :
    goal * bool =
  (* Lifts existentials in P to the top of the top-most bunch *)
  let p = lift_exists_bunch ~lift_above_and:true p in
  match is_existential p with
  | None -> ({ prog_vars; lambda; gamma; p; q }, false)
  | Some (x, tau_x, p') ->
      (* α-conversion if x appears in q or is already bound in Λ. x is bound in
         p, so it is not in fv p: the name only changes when q or Λ takes it.
         Λ can bind a name P and Q no longer mention (a size only some pruned
         type referred to, say), and the new entry must not shadow it. *)
      let taken =
        union_list [ fv p; fv q; of_list (List.map lambda ~f:to_identifier) ]
      in
      let new_x = fresh_name ~prefix:x taken in
      (* Now x is universally quantified in p (and doesn't appear in q) *)
      let annotated_new_x =
        {
          id = new_x;
          tau = { var_type = tau_x; qualifier = VarUniversal };
          idx = None;
        }
      in
      let new_lambda = lambda @ [ QIUniversal (new_x, tau_x) ] in
      let new_p = rename_variable x annotated_new_x p' in
      ({ prog_vars; lambda = new_lambda; gamma; p = new_p; q }, true)

let exists_premise =
  iterate_while_fired ~step:(fire_of_flag ~f:exists_premise_once)
