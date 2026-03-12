open Ir.Expr
open Ir.Assertions
open Base

(* p == |e| \/ p == [e] *)
let match_pure_sure (e : typed_expr) (p : assertion) : bool =
  match is_sure_pure p with
  | None -> false
  | Some e' -> equal_typed_expr e (normalize_equalities e')

let match_true = match_pure_sure { expr = ValB true; tau = TBoolean }

(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure/pure in smaller
    expressions. *)
let split_pure_sure (p : assertion) : assertion list =
  match p.p with
  | Pure e -> split_and e |> List.map ~f:(fun e -> Pure e |> aoat)
  | Sure e -> split_and e |> List.map ~f:(fun e -> Sure e |> aoat)
  | Dist _ | Relational _ | And _ | Star _ | Exist _ | Conditioning _ -> [ p ]
