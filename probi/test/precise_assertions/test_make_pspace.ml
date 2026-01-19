(** Tests for computation of probability spaces of precise assertions *)

open Base
open Precise_assertions
open Precise_assertions.Prob_space_t
open Test_utils

let print_pspace (pspace : resource) : unit =
  match pspace with
  | None -> print "invalid resource"
  | Some pspace ->
      Atoms_utils.all_atoms_of pspace.salg.atoms
      |> List.iter ~f:(fun at ->
          Printf.sprintf "mu%s = %s" (show_atom at)
            (Z3.Expr.to_string (pspace.mu at))
          |> Stdio.print_endline)

(* Probability space for a simple Dist assertion: k<1> ~ flip *)
let%expect_test _ =
  make_pspace kflip |> print_pspace;
  [%expect {|
    mu(Base 0) = (/ 1.0 2.0)
    mu(Base 1) = (/ 1.0 2.0)
  |}]

(* m<1> ~ Ber(p), should break right now *)
let%expect_test _ =
  (try make_pspace mber |> print_pspace
   with Failure s -> print ("Failure: " ^ s));
  [%expect {|
    mu(Base 0) = (+ 1.0 (* (- 1.0) p))
    mu(Base 1) = p
  |}]

(* Probability space for a simple Dist assertion: m<1> ~ Ber(0.7) *)
let%expect_test _ =
  make_pspace mber7 |> print_pspace;
  [%expect {|
    mu(Base 0) = (/ 3.0 10.0)
    mu(Base 1) = (/ 7.0 10.0)
  |}]

(* Probability space for Pure assertion: |(c = k ^ m)<1>| *)
let%expect_test _ =
  make_pspace csure |> print_pspace;
  [%expect {|
    mu(Base 0) = 0.0
    mu(Base 1) = 1.0
  |}]

(* More involved example: (k<1> ~ flip) * (m<1> ~ Ber(0.7)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  make_pspace (Star [ kflip; mber7; csure ]) |> print_pspace;
  [%expect
    {|
    mu(List [(Base 0); (Base 0); (Base 0)]) = 0.0
    mu(List [(Base 0); (Base 0); (Base 1)]) = (/ 3.0 20.0)
    mu(List [(Base 0); (Base 1); (Base 0)]) = 0.0
    mu(List [(Base 0); (Base 1); (Base 1)]) = (/ 7.0 20.0)
    mu(List [(Base 1); (Base 0); (Base 0)]) = 0.0
    mu(List [(Base 1); (Base 0); (Base 1)]) = (/ 3.0 20.0)
    mu(List [(Base 1); (Base 1); (Base 0)]) = 0.0
    mu(List [(Base 1); (Base 1); (Base 1)]) = (/ 7.0 20.0)
    |}]

(* Same but symbolic: (k<1> ~ flip) * (m<1> ~ Ber(p)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  make_pspace (Star [ kflip; mber; csure ]) |> print_pspace;
  [%expect
    {|
    mu(List [(Base 0); (Base 0); (Base 0)]) = 0.0
    mu(List [(Base 0); (Base 0); (Base 1)]) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(List [(Base 0); (Base 1); (Base 0)]) = 0.0
    mu(List [(Base 0); (Base 1); (Base 1)]) = (* (/ 1.0 2.0) p)
    mu(List [(Base 1); (Base 0); (Base 0)]) = 0.0
    mu(List [(Base 1); (Base 0); (Base 1)]) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(List [(Base 1); (Base 1); (Base 0)]) = 0.0
    mu(List [(Base 1); (Base 1); (Base 1)]) = (* (/ 1.0 2.0) p)
    |}]

(* (k<1> ~ flip) * (m<1> ~ flip) * |(k = m)<1>| *)
let%expect_test _ =
  make_pspace (Star [ kflip; mflip; kmequal ]) |> print_pspace;
  [%expect {| invalid resource |}]

(* C flip -> mv . (k<1> ~ flip) * |(m = mv)<1>| * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Conditioning (BernoulliI "p", "mv", Star [ kflip; mvequal; csure ])
  |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(Pair ((BooleanV true), (List [(Base 0); (Base 0); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 0); (Base 0); (Base 1)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 0); (Base 1); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 0); (Base 1); (Base 1)]))) = (* (/ 1.0 2.0) p)
    mu(Pair ((BooleanV true), (List [(Base 1); (Base 0); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 1); (Base 0); (Base 1)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 1); (Base 1); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV true), (List [(Base 1); (Base 1); (Base 1)]))) = (* (/ 1.0 2.0) p)
    mu(Pair ((BooleanV false), (List [(Base 0); (Base 0); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 0); (Base 0); (Base 1)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 0); (Base 1); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 0); (Base 1); (Base 1)]))) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(Pair ((BooleanV false), (List [(Base 1); (Base 0); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 1); (Base 0); (Base 1)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 1); (Base 1); (Base 0)]))) = 0.0
    mu(Pair ((BooleanV false), (List [(Base 1); (Base 1); (Base 1)]))) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    |}]
