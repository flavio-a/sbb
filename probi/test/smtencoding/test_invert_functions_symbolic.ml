(** Invertibility at a symbolic size [n]: for an integer [x] the inverse is
    searched at the concrete [invert_functions_symbolic_moduli] and the
    candidate checked against [n] itself (see
    [Smtencoding.Invert_functions.ask_invertible_affine]); a boolean [x] is
    searched directly, [n] quantified
    ([Smtencoding.Invert_functions.ask_invertible_uninterpreted]).

    The cases are the invertibility queries of [ot-unif] and
    [otp-unary-scale-up], with every integer param bounded by [n] (the [_b]
    variants of [test_invert_functions.ml]), as the check needs. Each verdict is
    printed as the raw status, so that a rejection through [UNKNOWN] (a timeout,
    or a candidate the check refutes) is told apart from an [UNSATISFIABLE]
    search. *)

open Ir.Types
open Ir.Expr
open! Base
open Test_common.Build
open Smt_fixtures
module Show = Test_common.Show

let n = size_ident "n"
let int_n = TIntegerBounded (BVar "n")
let mod_n e = binop_at Mod int_n e (id_e n)

let print_status (e : typed_expr) (y_vec : annotated_identifier list)
    (x : annotated_identifier) =
  Smtencoding.Invert_functions.ask_invertible ctx e y_vec x
  |> Z3.Solver.string_of_status |> Show.line

(* otp-unary-scale-up, symbolic: (x + vq) % n. The inverse is (v - vq) % n. *)
let%expect_test "otp: (x + vq) % n, solving for x" =
  let x = ident "x" int_n in
  let vq = ident "vq" int_n in
  print_status (mod_n (binop Plus (id_e x) (id_e vq))) [ n; vq ] x;
  [%expect {| satisfiable |}]

(* The size need not be among the params: here it is only in the types. *)
let%expect_test "otp: n only in the types" =
  let x = ident "x" int_n in
  let vq = ident "vq" int_n in
  print_status (mod_n (binop Plus (id_e x) (id_e vq))) [ vq ] x;
  [%expect {| satisfiable |}]

(* ot-unif, symbolic: ((c ? m1 : m0) + x) % n. The inverse is
   (v - (c ? m1 : m0)) % n, its coefficients depending on the boolean c. *)
let%expect_test "inv_b: ((c ? m1 : m0) + x) % n, solving for x" =
  let c = ident "c" TBoolean in
  let m0 = ident "m0" int_n in
  let m1 = ident "m1" int_n in
  let x = ident "x" int_n in
  let e =
    mod_n (binop Plus (ternary int_n (id_e c) (id_e m1) (id_e m0)) (id_e x))
  in
  print_status e [ c; m0; m1; n ] x;
  [%expect {| satisfiable |}]

(* Not invertible: when vq is false, x disappears. *)
let%expect_test "noinv_x_first_b: (.. + (vq ? x : r1)) % n, solving for x" =
  let c = ident "c" TBoolean in
  let vq = ident "vq" TBoolean in
  let m0 = ident "m0" int_n in
  let m1 = ident "m1" int_n in
  let r1 = ident "r1" int_n in
  let x = ident "x" int_n in
  let e =
    mod_n
      (binop Plus
         (ternary int_n (id_e c) (id_e m1) (id_e m0))
         (ternary int_n (id_e vq) (id_e x) (id_e r1)))
  in
  print_status e [ c; m0; m1; n; r1; vq ] x;
  [%expect {| unsatisfiable |}]

(* Not invertible: when vq is true, x disappears. *)
let%expect_test "noinv_x_second_b: (.. + (vq ? r0 : x)) % n, solving for x" =
  let c = ident "c" TBoolean in
  let vq = ident "vq" TBoolean in
  let m0 = ident "m0" int_n in
  let m1 = ident "m1" int_n in
  let r0 = ident "r0" int_n in
  let x = ident "x" int_n in
  let e =
    mod_n
      (binop Plus
         (ternary int_n (id_e c) (id_e m1) (id_e m0))
         (ternary int_n (id_e vq) (id_e r0) (id_e x)))
  in
  print_status e [ c; m0; m1; n; r0; vq ] x;
  [%expect {| unsatisfiable |}]

(* Invertible at every concrete modulus tried, but not for every n: (2 * x) % n
   is not injective when n is even. The search finds no affine inverse at
   M = 8 (an even modulus is among the defaults), so this is rejected; were it
   not, the check against the symbolic n would be. *)
let%expect_test "2 * x % n is not invertible for every n" =
  let x = ident "x" int_n in
  print_status (mod_n (binop Times (int_e 2) (id_e x))) [ n ] x;
  [%expect {| unsatisfiable |}]

(* The soundness of the whole scheme rests on the check: searching at M = 5
   alone, where 2 * x is invertible, finds the candidate (3 * v) % n, and the
   check against the symbolic n must refuse it (UNKNOWN, ie. not invertible).
   With {5, 7} the search would already fail: 2 has inverse 3 mod 5 but 4 mod
   7, and the coefficients are shared. *)
let%expect_test "2 * x % n searched at 5 only: the check refuses" =
  let saved = Local_config.get () in
  Local_config.init { saved with invert_functions_symbolic_moduli = [ 5 ] };
  let x = ident "x" int_n in
  print_status (mod_n (binop Times (int_e 2) (id_e x))) [ n ] x;
  Local_config.init saved;
  [%expect {| unknown |}]

(* A boolean x has no affine template, so it is searched directly, with the
   size quantified: x ^ (vq = 0) is its own inverse for every n. *)
let%expect_test "boolean x: x ^ (vq = 0), solving for x" =
  let x = ident "x" TBoolean in
  let vq = ident "vq" int_n in
  let vq_is_0 = binop_at Equal TBoolean (id_e vq) (int_e 0) in
  print_status (binop_at Xor TBoolean (id_e x) vq_is_0) [ vq ] x;
  [%expect {| satisfiable |}]

(* Not invertible: when vq <> 0, x disappears. *)
let%expect_test "boolean x: x && (vq = 0), solving for x" =
  let x = ident "x" TBoolean in
  let vq = ident "vq" int_n in
  let vq_is_0 = binop_at Equal TBoolean (id_e vq) (int_e 0) in
  print_status (binop_at And TBoolean (id_e x) vq_is_0) [ vq ] x;
  [%expect {| unsatisfiable |}]

(* Invertible only when n = 1. Were n a free constant of the query rather than
   universally quantified, the solver could pick n = 1 and answer
   satisfiable. *)
let%expect_test "boolean x: (n = 1) ? x : false is not invertible for every n" =
  let x = ident "x" TBoolean in
  let n_is_1 = binop_at Equal TBoolean (id_e n) (int_e 1) in
  print_status (ternary TBoolean n_is_1 (id_e x) (bool_e false)) [ n ] x;
  [%expect {| unsatisfiable |}]
