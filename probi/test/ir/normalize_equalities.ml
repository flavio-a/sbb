open Ir.Types
open Ir.Expr
open Base

let mk_id ?(qualifier = VarProgram) (id : string) (tau : basic_var_type) :
    typed_expr =
  {
    expr = Id { id; idx = None; tau = { var_type = TBasic tau; qualifier } };
    tau;
  }

let eq (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Equal, a, b); tau = TBoolean }

let plus (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Plus, a, b); tau = TInteger }

let snd_of (a : typed_expr) : typed_expr =
  { expr = Unop (Second, a); tau = second_type a.tau |> Option.value_exn }

let print (e : typed_expr) : unit = show_expr e.expr |> Stdlib.print_endline

let print_same (a : typed_expr) (b : typed_expr) : unit =
  equal_typed_expr (normalize_equalities a) (normalize_equalities b)
  |> Bool.to_string |> Stdlib.print_endline

let x = mk_id "x" TInteger
let y = mk_id "y" TInteger
let v = mk_id ~qualifier:VarConditioning "v" (TPair (TInteger, TInteger))

(* ========================================================================== *)
(* An identifier is the definiendum *)

let%expect_test "an identifier is moved to the left" =
  print (normalize_equalities (eq (plus x y) x));
  [%expect {| x = x + y |}]

let%expect_test "two identifiers are ranked by kind, then by name" =
  (* VarConditioning is defined in terms of VarProgram, not the other way
     round, so the conditioning variable is not the definiendum here. *)
  let w = mk_id ~qualifier:VarConditioning "w" TInteger in
  print (normalize_equalities (eq w x));
  print (normalize_equalities (eq x w));
  print (normalize_equalities (eq y x));
  [%expect {|
    x = w
    x = w
    x = y
    |}]

(* ========================================================================== *)
(* With no identifier to pick, the sides are still ordered *)

(* This is the multiparty-sum-bluebell-conditioning-match case: simplify_expr
   splitting a pair equality produces `snd v = e`, while the input file writes
   `e = snd v`. Both are the same fact, and elim_persistent can only discharge
   one against the other if they normalize to one expression. *)
let%expect_test "a fact and its mirror image normalize to the same expression" =
  print_same (eq (snd_of v) (plus x y)) (eq (plus x y) (snd_of v));
  [%expect {| true |}]

let%expect_test "normalization is idempotent" =
  let e = normalize_equalities (eq (snd_of v) (plus x y)) in
  equal_typed_expr e (normalize_equalities e)
  |> Bool.to_string |> Stdlib.print_endline;
  [%expect {| true |}]

let%expect_test "different facts stay different" =
  print_same (eq (snd_of v) (plus x y)) (eq (snd_of v) (plus x x));
  [%expect {| false |}]
