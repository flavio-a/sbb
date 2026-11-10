(** Tests for the inclusion map between the probability spaces of two precise
    assertions. *)

open Precise_assertions.Atoms
open Assertion_fixtures
open Smt_inclusion_map
open Base
module Show = Test_common.Show

let render_inclusion_map (m : (atom, atom option) List.Assoc.t option) : string
    =
  match m with
  | None -> ">> not included"
  | Some m ->
      m
      |> List.map ~f:(fun (at2, at1) ->
          match at1 with
          | None -> Printf.sprintf "%s  ->  /prob 0\\" (show_atom at2)
          | Some at1 ->
              Printf.sprintf "%s  ->  %s" (show_atom at2) (show_atom at1))
      |> String.concat ~sep:"\n"

let print_inclusion_map (m : (atom, atom option) List.Assoc.t option) : unit =
  Show.line (render_inclusion_map m)

(** For tests whose result depends on which model the SMT solver happens to pick
    (see comments below), rather than pinning down one specific output, check
    the actual output against a list of known-acceptable [variants] (as rendered
    by [render_inclusion_map]). Prints a fixed marker if [m] matches one of
    them, so the [%expect] block doesn't need updating when the solver picks a
    different (but still valid) variant. If none match, prints the actual output
    so the mismatch shows up as a normal expect-test diff. *)
let print_inclusion_map_one_of (variants : string list)
    (m : (atom, atom option) List.Assoc.t option) : unit =
  let actual = render_inclusion_map m in
  if List.mem variants actual ~equal:String.equal then
    Show.line "<< matches one of the expected variants >>"
  else Show.line actual

(* Identity *)
let%expect_test _ =
  inclusion_map_of kflip kflip |> print_inclusion_map;
  [%expect
    {|
    (AtList [(AtBase 0)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 1)])  ->  (AtList [(AtBase 1)])
    |}]

(* Unrelated spaces *)
let%expect_test _ =
  inclusion_map_of kflip cflip |> print_inclusion_map;
  [%expect {| >> not included |}]

(* Trivial inclusion *)
let%expect_test _ =
  inclusion_map_of kflip (Star [ kflip; cflip ]) |> print_inclusion_map;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 0); (AtBase 1)])  ->  (AtList [(AtBase 0)])
    (AtList [(AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1)])
    (AtList [(AtBase 1); (AtBase 1)])  ->  (AtList [(AtBase 1)])
    |}]

(* Actually involved example *)
let%expect_test _ =
  inclusion_map_of (Star [ mber7; cflip ]) (Star [ kflip; mber7; csure ])
  |> print_inclusion_map;
  [%expect
    {|
    (AtList [(AtBase 0); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 0)])
    (AtList [(AtBase 0); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase 1)])
    (AtList [(AtBase 1); (AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase 0)])
    |}]

(* Inclusion map but the pspaces are in the wrong order *)
let%expect_test _ =
  inclusion_map_of (Star [ kflip; mber7; csure ]) (Star [ mber7; cflip ])
  |> print_inclusion_map;
  [%expect {| >> not included |}]

(* m ~ Ber(0.7) * c ~ Ber(0.6) included in k ~ flip * m ~ Ber(0.7) * |c = k ^ m|
   Note that here <= is not valid, but there is inclusion between the atoms *)
let%expect_test _ =
  inclusion_map_of (Star [ mber7; cber6 ]) (Star [ kflip; mber7; csure ])
  |> print_inclusion_map;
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

   Note that this test is fragile because which atom has probability 0 depends
   on the SMT-solver choice of p. *)
let%expect_test _ =
  inclusion_map_of (Star [ mber; mber ]) (Star [ mber; purep01 ])
  |> print_inclusion_map_one_of
       [
         "(AtList [(AtBase 0); (AtBase 0)])  ->  /prob 0\\\n\
          (AtList [(AtBase 1); (AtBase 0)])  ->  (AtList [(AtBase 1); (AtBase \
          1)])";
         "(AtList [(AtBase 0); (AtBase 0)])  ->  (AtList [(AtBase 0); (AtBase \
          0)])\n\
          (AtList [(AtBase 1); (AtBase 0)])  ->  /prob 0\\";
       ];
  [%expect {| << matches one of the expected variants >> |}]

(* On the same line: [p = f1.0] is included in C Ber(p) -> b . |b = true| for
   the value p = 1.0

   The inclusion in (BooleanV false) is technically correct, for instance when
   p = 0. Therefore, also this test is fragile and depends on SMT. *)
let%expect_test _ =
  inclusion_map_of
    (Conditioning (BernoulliI "p", "b", sure_eq (Id "b") (ValB true)))
    (Pure (Binop (Equal, Id "p", ValR 1.0)))
  |> print_inclusion_map_one_of
       [
         "(AtList [(AtBase 0)])  ->  (AtPair ((BooleanV true), (AtList \
          [(AtBase 0)])))";
         "(AtList [(AtBase 0)])  ->  (AtPair ((BooleanV false), (AtList \
          [(AtBase 0)])))";
       ];
  [%expect {| << matches one of the expected variants >> |}]

(* Also [p = f1.0] is "included" in C Ber(p) -> b . |b = false| for the value
   p = 0.5, because they are both unsatisfiable. *)
let%expect_test _ =
  inclusion_map_of
    (Conditioning (BernoulliI "p", "b", sure_eq (Id "b") (ValB false)))
    (Pure (Binop (Equal, Id "p", ValR 1.0)))
  |> print_inclusion_map;
  [%expect
    {| (AtList [(AtBase 0)])  ->  (AtPair ((BooleanV false), (AtList [(AtBase 0)]))) |}]
