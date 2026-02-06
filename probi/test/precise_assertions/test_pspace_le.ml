(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Test_utils

let print_le_wrapped p q =
  let p_pspace = make_pspace p in
  let q_pspace = make_pspace q in
  Pspace_ordering.le ctx vars p_pspace q_pspace |> Bool.to_string |> print

(* Reflexivity *)
let%expect_test _ =
  print_le_wrapped kflip kflip;
  [%expect {| true |}]

(* Unrelated spaces *)
let%expect_test _ =
  print_le_wrapped kflip cflip;
  [%expect {| false |}]

(* Trivial inclusion *)
let%expect_test _ =
  print_le_wrapped kflip (Star [ kflip; cflip ]);
  [%expect {| true |}]

(* One-time pad unary
   (k ~ flip) * (m ~ Ber(0.7)) * |(c = k ^ m)|  ⊢  (m ~ Ber(0.7)) * (c ~ flip) *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cflip ]) (Star [ kflip; mber7; csure ]);
  [%expect {| true |}]

(* Same as above but the probabilities don't match *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cber6 ]) (Star [ kflip; mber7; csure ]);
  [%expect {| false |}]

(* Same as above but symbolic (m ~ Ber(p)) *)
let%expect_test _ =
  print_le_wrapped (Star [ mber; cflip ]) (Star [ kflip; mber; csure ]);
  [%expect {| true |}]

(* This is roughly C-UNIT-R.
   (k ~ flip) * (m ~ Ber(p)) * |(c = k ^ m)|
    ⊣⊢
   C Ber(p) -> mv . (k ~ flip) * |(m = mv)| * |(c = k ^ m)|   *)
let%expect_test _ =
  let p : Ast.Syntax.assertion = Star [ kflip; mber; csure ] in
  let q : Ast.Syntax.assertion =
    Conditioning (BernoulliI "p", "mv", Star [ kflip; mvequal; csure ])
  in
  print_le_wrapped p q;
  print " ";
  print_le_wrapped q p;
  [%expect {| true true |}]

(* C Ber(p) -> b . |b = true| ⊣⊢ [p = 1]  *)
let%expect_test _ =
  let p : Ast.Syntax.assertion =
    Conditioning
      (BernoulliI "p", "b", Sure (Comparison (Equal, Id "b", ValB true), 1))
  in
  let q : Ast.Syntax.assertion = Pure (Comparison (Equal, Id "p", ValR 1.0)) in
  print_le_wrapped p q;
  print " ";
  print_le_wrapped q p;
  [%expect {| true true |}]

(* bp := Ber(p)
   (m ~ bp) * (m ~ bp) * (m ~ bp)  ⊣⊢  (m ~ bp) * [(p = 0) \/ p = 1] *)
let%expect_test _ =
  let p : Ast.Syntax.assertion = Star [ mber; mber; mber ] in
  let q : Ast.Syntax.assertion = Star [ mber; purep01 ] in
  print_le_wrapped p q;
  print " ";
  print_le_wrapped q p;
  [%expect {| true true |}]
