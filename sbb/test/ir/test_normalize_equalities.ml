open Ir.Types
open Ir.Expr
open Test_common.Build
module Show = Test_common.Show

let eq (a : typed_expr) (b : typed_expr) : typed_expr =
  binop_at Equal TBoolean a b

let plus (a : typed_expr) (b : typed_expr) : typed_expr =
  binop_at Plus TInteger a b

let print_same (a : typed_expr) (b : typed_expr) : unit =
  equal_typed_expr (normalize_equalities a) (normalize_equalities b)
  |> Show.bool

let x = var_e "x" TInteger
let y = var_e "y" TInteger
let v = var_e ~qualifier:VarConditioning "v" (TPair (TInteger, TInteger))

(* ========================================================================== *)
(* An identifier is the definiendum *)

let%expect_test "an identifier is moved to the left" =
  Show.expr (normalize_equalities (eq (plus x y) x));
  [%expect {| x = x + y |}]

let%expect_test "two identifiers are ranked by kind, then by name" =
  (* VarConditioning is defined in terms of VarProgram, not the other way
     round, so the conditioning variable is not the definiendum here. *)
  let w = var_e ~qualifier:VarConditioning "w" TInteger in
  Show.expr (normalize_equalities (eq w x));
  Show.expr (normalize_equalities (eq x w));
  Show.expr (normalize_equalities (eq y x));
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
  print_same (eq (snd_e v) (plus x y)) (eq (plus x y) (snd_e v));
  [%expect {| true |}]

let%expect_test "normalization is idempotent" =
  let e = normalize_equalities (eq (snd_e v) (plus x y)) in
  equal_typed_expr e (normalize_equalities e) |> Show.bool;
  [%expect {| true |}]

let%expect_test "different facts stay different" =
  print_same (eq (snd_e v) (plus x y)) (eq (snd_e v) (plus x x));
  [%expect {| false |}]
