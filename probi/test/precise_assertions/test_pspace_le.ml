(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Test_utils

let print_le_wrapped p q =
  let p_pspace = Option.value_exn (make_pspace p) in
  let q_pspace = Option.value_exn (make_pspace q) in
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

(* Actually involved example *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cflip ]) (Star [ kflip; mber7; csure ]);
  [%expect {| true |}]

(* Same as above but the probabilities don't match *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cber6 ]) (Star [ kflip; mber7; csure ]);
  [%expect {| false |}]

(* Same as above but symbolic (m ~ Ber(p) *)
let%expect_test _ =
  print_le_wrapped (Star [ mber; cflip ]) (Star [ kflip; mber; csure ]);
  [%expect {| true |}]

(* (k<1> ~ flip) * (m<1> ~ Ber(p)) * |(c = k ^ m)<1>|
    ⊣⊢
   C flip -> mv . (k<1> ~ flip) * |(m = mv)<1>| * |(c = k ^ m)<1>|   *)
let%expect_test _ =
  let p : Assertions.Syntax.assertion = Star [ kflip; mber; csure ] in
  let q : Assertions.Syntax.assertion =
    Conditioning (BernoulliI "p", "mv", Star [ kflip; mvequal; csure ])
  in
  print_le_wrapped p q;
  print " ";
  print_le_wrapped q p;
  [%expect {| true true |}]
