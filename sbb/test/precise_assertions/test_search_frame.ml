(** Tests for syntactic frame inference: the part of [P] that is not needed to
    prove [Q]. *)

open Ast.Syntax
open Precise_assertions.Precise_assertion
open Precise_assertions.Search_frame
open Assertion_fixtures
open Base
module Show = Test_common.Show

let print_frame_inferred ?(vars = vars) (p : assertion) (q : assertion) : unit =
  let _, p_frames =
    compute_frame ctx vars
      (make_precise ~vars (with_prob_bounds p))
      (make_precise ~vars q)
  in
  Show.line "Frames:";
  List.iter p_frames ~f:(fun ppl ->
      show_precise_assertion_leaf ppl |> Show.line)

(* Conditioning: no frame to infer *)
let%expect_test _ =
  let p = Conditioning (BernoulliI "p", "b", sure_eq (Id "b") (ValB true)) in
  let q = Pure (ValB true) in
  print_frame_inferred p q;
  [%expect {| Frames: |}]

(* Post is true, everything (with at least two atoms) is a frame *)
let%expect_test _ =
  let p = Star [ kflip; mber; csure ] in
  let q = Pure (ValB true) in
  print_frame_inferred p q;
  [%expect
    {|
      Frames:
      (PreciseDist ({ expr = k; tau = Bool }, Ber(0.50)))
      (PreciseDist ({ expr = m; tau = Bool }, Ber(p)))
    |}]

(* One-time pad, no frame
   (k ~ flip) * (m ~ Ber(p)) * |(c = k ^ m)|  ⊢  (m ~ Ber(p)) * (c ~ flip) *)
let%expect_test _ =
  print_frame_inferred (Star [ kflip; mber; csure ]) (Star [ mber; cflip ]);
  [%expect {| Frames: |}]

(* One-time pad but with less conclusion. Still no frame
   (k ~ flip) * (m ~ Ber(p)) * |(c = k ^ m)|  ⊢  (c ~ flip) *)
let%expect_test _ =
  print_frame_inferred (Star [ kflip; mber; csure ]) (Star [ cflip ]);
  [%expect {| Frames: |}]

(* One-time pad but there's a useless ownership of x
   (k ~ flip) * (m ~ Ber(p)) * |(c = k ^ m)| * (x ~ U(32))  ⊢  (m ~ Ber(p)) * (c ~ flip) *)
let%expect_test _ =
  print_frame_inferred
    (Star [ kflip; mber; csure; Dist ((Id "x", 1), Uniform (BConst 32)) ])
    (Star [ mber; cflip ]);
  [%expect
    {|
      Frames:
      (PreciseDist ({ expr = x; tau = Int }, U(32)))
    |}]
