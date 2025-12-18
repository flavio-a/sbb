(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Precise_assertions.Prob_space_t
open Test_state

let make_pstate =
  Fn.compose
    (Prob_space.probspace_of_precise_assertion ctx vars "test")
    Solver.Solver_assertions.solver_of_syntax

let print = Stdio.print_string

let print_pspace (pspace : resource) : unit =
  match pspace with
  | None -> print "invalid resource"
  | Some pspace ->
      Atoms_utils.all_atoms_of pspace.salg.atoms
      |> List.iter ~f:(fun at ->
          Printf.sprintf "mu%s = %.2f" (show_atom at) (pspace.mu at)
          |> Stdio.print_endline)

(* Probability space for a simple Dist assertion: k<1> ~ flip *)
let%expect_test _ =
  make_pstate kflip |> print_pspace;
  [%expect {|
    mu(Base 0) = 0.50
    mu(Base 1) = 0.50
  |}]

(* m<1> ~ Ber(p), should break right now *)
let%expect_test _ =
  (try make_pstate mber |> print_pspace
   with Failure s -> print ("Failure: " ^ s));
  [%expect {| Failure: Probabilities of BernoulliI not implemented |}]

(* Probability space for a simple Dist assertion: m<1> ~ Ber(0.7) *)
let%expect_test _ =
  make_pstate mber7 |> print_pspace;
  [%expect {|
    mu(Base 0) = 0.30
    mu(Base 1) = 0.70
  |}]

(* Probability space for Pure assertion: |(c = k ^ m)<1>| *)
let%expect_test _ =
  make_pstate csure |> print_pspace;
  [%expect {|
    mu(Base 0) = 0.00
    mu(Base 1) = 1.00
  |}]

(* (k<1> ~ flip) * (m<1> ~ Ber(0.7)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  make_pstate (Star [ kflip; mber7; csure ]) |> print_pspace;
  [%expect
    {|
    mu(List [(Base 0); (Base 0); (Base 0)]) = 0.00
    mu(List [(Base 0); (Base 0); (Base 1)]) = 0.15
    mu(List [(Base 0); (Base 1); (Base 0)]) = 0.00
    mu(List [(Base 0); (Base 1); (Base 1)]) = 0.35
    mu(List [(Base 1); (Base 0); (Base 0)]) = 0.00
    mu(List [(Base 1); (Base 0); (Base 1)]) = 0.15
    mu(List [(Base 1); (Base 1); (Base 0)]) = 0.00
    mu(List [(Base 1); (Base 1); (Base 1)]) = 0.35
    |}]

(* (k<1> ~ flip) * (m<1> ~ Ber(0.7)) * |(k = m)<1>| *)
let%expect_test _ =
  make_pstate (Star [ kflip; mber7; kmequal ]) |> print_pspace;
  [%expect {| invalid resource |}]
