open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure/pure in smaller
    expressions. *)
let split_pure_sure (p : assertion) : assertion list =
  match p.p with
  | Pure e -> split_and e |> List.map ~f:(fun e -> Pure e |> aoat)
  | Sure e -> split_and e |> List.map ~f:(fun e -> Sure e |> aoat)
  | Dist _ | Relational _ | And _ | Star _ | Exist _ | Conditioning _ -> [ p ]

(* Eliminate all occurences of |e| and [e] from ps *)
let elim_pure_sure (e : typed_expr) : assertion list -> assertion list =
  List.filter ~f:(Fn.non (match_pure_sure e))

let elim_something (e : typed_expr) : assertion list -> bool =
  List.exists ~f:(match_pure_sure e)

let elim_persistent ({ lambda; gamma; p; q } : goal) : step_output =
  (* Lifts sure (and pure) in Q to the top of bunches *)
  let q = sure_no_and q in
  match is_star q with
  | None -> NotFired { lambda; gamma; p; q }
  | Some qs ->
      (* Splits up conjoined assertions, removes any assertion that is just [true] or |true| from qs *)
      let qs =
        qs
        |> List.concat_map ~f:split_pure_sure
        |> List.filter ~f:(Fn.non match_true)
      in
      let qs', fired =
        (* For every expression in gamma, removes them from Q *)
        List.fold gamma ~init:(qs, false) ~f:(fun (qs', fired) e ->
            (elim_pure_sure e qs', fired || elim_something e qs'))
      in
      let new_goal = { lambda; gamma; p; q = Star qs' |> aoat } in
      if List.is_empty qs' then Fired []
      else if fired then Fired [ new_goal ]
      else NotFired new_goal
