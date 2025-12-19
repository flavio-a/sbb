(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Precise_assertions.Prob_space_t
open Test_utils

let print_hashtbl (htable : (atom * atom) list option) : unit =
  match htable with
  | None -> print ">> not included"
  | Some htable ->
      List.iter htable ~f:(fun a ->
          Printf.sprintf "(%s, %s)" (show_atom (fst a)) (show_atom (snd a))
          |> Stdio.print_endline)

let get_inclusion_map_wrapped p q =
  let p_pspace = Option.value_exn (make_pspace p) in
  let q_pspace = Option.value_exn (make_pspace q) in
  Pspace_ordering.get_inclusion_map ctx vars p_pspace q_pspace

(* Identity *)
let%expect_test _ =
  get_inclusion_map_wrapped kflip kflip |> print_hashtbl;
  [%expect {|
    ((Base 0), (Base 0))
    ((Base 1), (Base 1))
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
    ((List [(Base 0); (Base 0)]), (Base 0))
    ((List [(Base 0); (Base 1)]), (Base 0))
    ((List [(Base 1); (Base 0)]), (Base 1))
    ((List [(Base 1); (Base 1)]), (Base 1))
    |}]

(* Actually involved example *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ mber7; cflip ])
    (Star [ kflip; mber7; csure ])
  |> print_hashtbl;
  [%expect
    {|
    ((List [(Base 0); (Base 0); (Base 0)]), (List [(Base 0); (Base 1)]))
    ((List [(Base 0); (Base 0); (Base 1)]), (List [(Base 0); (Base 0)]))
    ((List [(Base 0); (Base 1); (Base 0)]), (List [(Base 1); (Base 0)]))
    ((List [(Base 0); (Base 1); (Base 1)]), (List [(Base 1); (Base 1)]))
    ((List [(Base 1); (Base 0); (Base 0)]), (List [(Base 0); (Base 0)]))
    ((List [(Base 1); (Base 0); (Base 1)]), (List [(Base 0); (Base 1)]))
    ((List [(Base 1); (Base 1); (Base 0)]), (List [(Base 1); (Base 1)]))
    ((List [(Base 1); (Base 1); (Base 1)]), (List [(Base 1); (Base 0)]))
    |}]

(* Inclusion map but the pspaces are in the wrong order *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ kflip; mber7; csure ])
    (Star [ mber7; cflip ])
  |> print_hashtbl;
  [%expect {| >> not included |}]

(* This is good check for testing <= later *)
let%expect_test _ =
  get_inclusion_map_wrapped
    (Star [ mber7; cber6 ])
    (Star [ kflip; mber7; csure ])
  |> Option.is_some |> Bool.to_string |> print;
  [%expect {| true |}]
