open Ir.Expr
open Ir.Assertions

val match_pure_sure : typed_expr -> assertion -> bool
(** [p == |e|] or [p == [e]] *)

val match_true : assertion -> bool
(** [p == |true|] or [p == [true]] *)

val split_pure_sure : assertion -> assertion list
(** Uses [|b1 ∧ b2|] <-> [|b1| * |b2|] to split sure/pure in smaller
    expressions. Actually returns a list of assertions to be *-conjoined. *)
