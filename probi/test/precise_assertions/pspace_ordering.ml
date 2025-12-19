(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Precise_assertions.Prob_space_t
open Test_utils

let print_hashtbl (htable : atom Pspace_ordering.atom_hashtbl option) : unit =
  match htable with
  | None -> print ">> not included"
  | Some htable ->
      htable |> Hashtbl.to_alist
      |> List.iter ~f:(fun a ->
          Printf.sprintf "(%s, %s)" (show_atom (fst a)) (show_atom (snd a))
          |> Stdio.print_endline)

let print_inclusion_map_wrapped p q =
  let p_pspace = Option.value_exn (make_pspace p) in
  let q_pspace = Option.value_exn (make_pspace q) in
  Pspace_ordering.inclusion_map ctx vars p_pspace q_pspace |> print_hashtbl

(* Identity *)
let%expect_test _ =
  print_inclusion_map_wrapped kflip kflip;
  [%expect {|
    ((Base 1), (Base 1))
    ((Base 0), (Base 0))
    |}]

(* Unrelated spaces *)
let%expect_test _ =
  print_inclusion_map_wrapped kflip cflip;
  [%expect {| >> not included |}]

(* Trivial inclusion *)
let%expect_test _ =
  print_inclusion_map_wrapped kflip (Star [ kflip; cflip ]);
  [%expect
    {|
    ((List [(Base 0); (Base 0)]), (Base 0))
    ((List [(Base 0); (Base 1)]), (Base 0))
    ((List [(Base 1); (Base 1)]), (Base 1))
    ((List [(Base 1); (Base 0)]), (Base 1))
    |}]

(* Actually involved example *)
let%expect_test _ =
  print_inclusion_map_wrapped
    (Star [ mber7; cflip ])
    (Star [ kflip; mber7; csure ]);
  [%expect
    {|
    ((List [(Base 1); (Base 0); (Base 0)]), (List [(Base 0); (Base 0)]))
    ((List [(Base 0); (Base 0); (Base 1)]), (List [(Base 0); (Base 0)]))
    ((List [(Base 1); (Base 0); (Base 1)]), (List [(Base 0); (Base 1)]))
    ((List [(Base 1); (Base 1); (Base 0)]), (List [(Base 1); (Base 1)]))
    ((List [(Base 0); (Base 1); (Base 1)]), (List [(Base 1); (Base 1)]))
    ((List [(Base 0); (Base 1); (Base 0)]), (List [(Base 1); (Base 0)]))
    ((List [(Base 0); (Base 0); (Base 0)]), (List [(Base 0); (Base 1)]))
    ((List [(Base 1); (Base 1); (Base 1)]), (List [(Base 1); (Base 0)]))
    |}]

(* Inclusion map but the pspaces are in the wrong order *)
let%expect_test _ =
  print_inclusion_map_wrapped
    (Star [ kflip; mber7; csure ])
    (Star [ mber7; cflip ]);
  [%expect {| >> not included |}]
