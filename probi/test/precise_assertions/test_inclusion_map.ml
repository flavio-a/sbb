(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Precise_assertions.Prob_space_t
open Test_utils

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

let get_inclusion_map_wrapped p q =
  let p_pspace = make_pspace p in
  let q_pspace = make_pspace q in
  Pspace_ordering.get_inclusion_map ctx vars p_pspace q_pspace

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
   for some value of p, not all of them *)
let%expect_test _ =
  get_inclusion_map_wrapped (Star [ mber; mber ]) (Star [ mber; purep01 ])
  |> print_hashtbl;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0)])  ->  /prob 0\
    (AtList [(AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 1)])
    |}]
