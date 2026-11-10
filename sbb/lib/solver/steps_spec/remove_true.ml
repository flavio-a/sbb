open Ir.Expr
open State_t
open Normalizing_steps_t
open Base

(* Removes [true] and |true| from gamma *)
let remove_true_inner ({ prog_vars; lambda; gamma; p; q } : goal) : goal * bool
    =
  let new_gamma =
    List.filter gamma
      ~f:(Fn.non (equal_typed_expr { expr = ValB true; tau = TBoolean }))
  in
  ( { prog_vars; lambda; gamma = new_gamma; p; q },
    List.length new_gamma < List.length gamma )

let remove_true = fire_of_flag ~f:remove_true_inner
