(** Tests for computation of probability spaces of precise assertions *)

open Precise_assertions.Atoms
open Test_utils
open Get_inclusion_map
open Base

let print_hashtbl (htable : (atom, atom option) List.Assoc.t option) : unit =
  match htable with
  | None -> print ">> not included"
  | Some htable ->
      List.iter htable ~f:(fun (at2, at1) ->
          Stdio.print_endline
            (match at1 with
            | None -> Printf.sprintf "%s  ->  /prob 0\\" (show_atom at2)
            | Some at1 ->
                Printf.sprintf "%s  ->  %s" (show_atom at2) (show_atom at1)))

(* Identity *)
let%expect_test _ =
  get_inclusion_map_wrapped kflip kflip |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 1)])  ->  (AtList [(AtBase 1)])
    |}]

(* Unrelated spaces *)
let%expect_test _ =
  get_inclusion_map_wrapped kflip cflip |> print_hashtbl;
  [%expect {| >> not included |}]

(* Trivial inclusion *)
let%expect_test _ =
  get_inclusion_map_wrapped kflip (Star [ kflip; cflip ]) |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 0); (AtBase 1)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1)])
    (AtList [(AtBase 1); (AtBase 1)])  ->  (AtList [(AtBase 1)])
    |}]

(* Actually involved example *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ mber7; cflip ])
    (Star [ kflip; mber7; csure ])
  |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 0)])
    (AtList [(AtBase 0); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 0)])
    |}]

(* Inclusion map but the pspaces are in the wrong order *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ kflip; mber7; csure ])
    (Star [ mber7; cflip ])
  |> print_hashtbl;
  [%expect {| >> not included |}]

(* m ~ Ber(0.7) * c ~ Ber(0.6) included in k ~ flip * m ~ Ber(0.7) * |c = k ^ m|
   Note that here <= is not valid, but there is inclusion between the atoms *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ mber7; cber6 ])
    (Star [ kflip; mber7; csure ])
  |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 0)])
    (AtList [(AtBase 0); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 0)])
    |}]

(* Somewhat unexpected example: m ~ Ber(p) * m ~ Ber(p) is, in fact, included in
   m ~ Ber(p) * [(p = f0.0) \/ p = f1.0] because the inclusion map is computed
   for some value of p, not all of them.

   Note that this test is somewhat fragile because which atom has probability 0
   depends on the SMT-solver choice of p. *)
let%expect_test _ =
  get_inclusion_map_wrapped (Star [ mber; mber ]) (Star [ mber; purep01 ])
  |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0)])  ->  /prob 0\
    (AtList [(AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 1)])
    |}]

(* On the same line: [p = f1.0] is included in C Ber(p) -> b . |b = true| for
   the value p = 1.0

   The inclusion is in (BooleanV false) because this is technically correct, for
   instance when p = 0 *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Conditioning (BernoulliI "p", "b", sure_eq (Id "b") (ValB true)))
    (Pure (Comparison (Equal, Id "p", ValR 1.0)))
  |> print_hashtbl;
  [%expect
    {| (AtList [(AtBase 0)])  ->  (AtPair ((BooleanV false), (AtList [(AtBase 0)]))) |}]

(* Also [p = f1.0] is "included" in C Ber(p) -> b . |b = false| for the value
   p = 0.5, because they are both unsatisfiable. *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Conditioning (BernoulliI "p", "b", sure_eq (Id "b") (ValB false)))
    (Pure (Comparison (Equal, Id "p", ValR 1.0)))
  |> print_hashtbl;
  [%expect
    {| (AtList [(AtBase 0)])  ->  (AtPair ((BooleanV false), (AtList [(AtBase 0)]))) |}]
