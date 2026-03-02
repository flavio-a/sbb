open Ir.Assertions
open Ir.Transformations
open State_t
open Base

(* (∃ x . P) ⊢ Q   iff    ∀ x. (P ⊢ Q)     under suitable α-conversion.  *)
let exists_premise_once ({ lambda; gamma; p; q } : goal) : goal * bool =
  (* Lifts existentials in P to the top of the top-most bunch *)
  let p = lift_exists_bunch p in
  match is_existential p with
  | None -> ({ lambda; gamma; p; q }, false)
  | Some (x, tau_x, p') ->
      let new_lambda = QIUniversal (x, tau_x) :: lambda in
      ({ lambda = new_lambda; gamma; p = p'; q }, true)

let exists_premise =
  Fired_utils.iterate_while_fired
    ~step:(Fired_utils.fire_of_flag ~f:exists_premise_once)
