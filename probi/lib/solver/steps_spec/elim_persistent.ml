open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

(* p == |e| \/ p == [e] *)
let match_pure_sure (e : typed_expr) (p : assertion) : bool =
  is_sure_pure p
  >>= (fun e' -> Option.some_if (equal_typed_expr e e') ())
  |> Option.is_some

(* Eliminate all occurences of |e| and [e] from ps *)
let elim_pure_sure (e : typed_expr) : assertion list -> assertion list =
  List.filter ~f:(Fn.compose not (match_pure_sure e))

let elim_something (e : typed_expr) : assertion list -> bool =
  List.exists ~f:(match_pure_sure e)

let elim_persistent_inner ({ lambda; gamma; p; q } : goal) : goal * bool =
  (* Lifts sure (and pure) in Q to the top of bunches *)
  let q = sure_no_and q in
  match is_star q with
  | None -> ({ lambda; gamma; p; q }, false)
  | Some qs ->
      let qs', fired =
        (* For every expression in gamma, removes them from Q *)
        List.fold gamma ~init:(qs, false) ~f:(fun (qs', fired) e ->
            (elim_pure_sure e qs', fired || elim_something e qs'))
      in
      ({ lambda; gamma; p; q = Star qs' |> aoat }, fired)

let elim_persistent = fire_of_flag ~f:elim_persistent_inner
