(** Tests for computation of probability spaces of precise assertions *)

open Smtencoding.Encode_program_states
open Precise_assertions.Atoms
open Precise_assertions.Prob_space_t
open Test_utils
open Base

let print_pspace (pspace : prob_space) : unit =
  let solver = Smtencoding.Smt_utils.Z3Batch.create () in
  let accessors, _ = make_vars_accessors ~prefix:"_u_st_" vars in
  match
    Smtencoding.Smt_utils.Z3Batch.check solver
      [ pspace.has_model_constraint accessors ]
  with
  | `Unknown -> Stdio.print_endline "SMT solver failure"
  | `Unsat -> Stdio.print_endline "invalid resource"
  | `Sat ->
      all_atoms_of pspace.atoms
      |> List.iter ~f:(fun at ->
          Printf.sprintf "mu%s = %s" (show_atom at)
            (Smtml.Expr.to_string (pspace.mu at))
          |> Stdio.print_endline)

(* Probability space for a simple Dist assertion: k<1> ~ flip *)
let%expect_test _ =
  kflip |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = 0.5
    mu(AtList [(AtBase 1)]) = 0.5
    |}]

(* m<1> ~ Ber(p) *)
let%expect_test _ =
  mber |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = (real.sub 1. p)
    mu(AtList [(AtBase 1)]) = p
    |}]

(* Probability space for a simple Dist assertion: m<1> ~ Ber(0.7) *)
let%expect_test _ =
  mber7 |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = 0.3
    mu(AtList [(AtBase 1)]) = 0.7
    |}]

(* Probability space for Pure assertion: |(c = k ^ m)<1>| *)
let%expect_test _ =
  csure |> make_pspace |> print_pspace;
  [%expect {| mu(AtList [(AtBase 0)]) = 1. |}]

(* More involved example: (k<1> ~ flip) * (m<1> ~ Ber(0.7)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Star [ kflip; mber7; csure ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0); (AtBase 0)]) = 0.15
    mu(AtList [(AtBase 0); (AtBase 1); (AtBase 0)]) = 0.35
    mu(AtList [(AtBase 1); (AtBase 0); (AtBase 0)]) = 0.15
    mu(AtList [(AtBase 1); (AtBase 1); (AtBase 0)]) = 0.35
    |}]

(* Same but symbolic: (k<1> ~ flip) * (m<1> ~ Ber(p)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Star [ kflip; mber; csure ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0); (AtBase 0)]) = (real.mul (real.mul 0.5 (real.sub 1. p)) 1.)
    mu(AtList [(AtBase 0); (AtBase 1); (AtBase 0)]) = (real.mul (real.mul 0.5 p) 1.)
    mu(AtList [(AtBase 1); (AtBase 0); (AtBase 0)]) = (real.mul (real.mul 0.5 (real.sub 1. p)) 1.)
    mu(AtList [(AtBase 1); (AtBase 1); (AtBase 0)]) = (real.mul (real.mul 0.5 p) 1.)
    |}]

(* (k<1> ~ flip) * (m<1> ~ flip) * |(k = m)<1>| *)
let%expect_test _ =
  Star [ kflip; mflip; kmequal ] |> make_pspace |> print_pspace;
  [%expect {| invalid resource |}]

(* C flip -> mv . (k<1> ~ flip) * |(m = mv)<1>| * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Conditioning (BernoulliI "p", "mv", Star [ kflip; mvequal; csure ])
  |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtPair ((BooleanV false), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (real.mul 0.5 (real.sub 1. p))
    mu(AtPair ((BooleanV false), (AtList [(AtBase 1); (AtBase 0); (AtBase 0)]))) = (real.mul 0.5 (real.sub 1. p))
    mu(AtPair ((BooleanV true), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (real.mul 0.5 p)
    mu(AtPair ((BooleanV true), (AtList [(AtBase 1); (AtBase 0); (AtBase 0)]))) = (real.mul 0.5 p)
    |}]

(* C U(3) -> v . [0 <= v && v < 3] * |(x + y = v)<1>| * x<1> ~ U(2) *)
let%expect_test _ =
  Conditioning
    ( Uniform 3,
      "v",
      Star
        [
          Pure
            (BAnd
               ( Comparison (LessOrEqual, ValI 0, Id "v"),
                 Comparison (LessThan, Id "v", ValI 3) ));
          Sure (Comparison (Equal, Binop (Plus, Id "x", Id "y"), Id "v"), 1);
          Dist ((Id "x", 1), Uniform 2);
        ] )
  |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = 0.166666666667
    mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = 0.166666666667
    mu(AtPair ((IntegerV 1), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = 0.166666666667
    mu(AtPair ((IntegerV 1), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = 0.166666666667
    mu(AtPair ((IntegerV 2), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = 0.166666666667
    mu(AtPair ((IntegerV 2), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = 0.166666666667
    |}]

(* Somewhat unexpected example: m<1> ~ Ber(p) * m<1> ~ Ber(p) is, in fact,
   satisfiable because it's for some value of p, not all of them *)
let%expect_test _ =
  Star [ mber; mber ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0)]) = (real.mul (real.sub 1. p) (real.sub 1. p))
    mu(AtList [(AtBase 0); (AtBase 1)]) = (real.mul (real.sub 1. p) p)
    mu(AtList [(AtBase 1); (AtBase 0)]) = (real.mul p (real.sub 1. p))
    mu(AtList [(AtBase 1); (AtBase 1)]) = (real.mul p p)
    |}]

(* C U(2) -> v . |(x, x) = (v, v * 2)| * |x = v|. This is unsat *)
let%expect_test _ =
  Conditioning
    ( Uniform 2,
      "v",
      Star
        [
          Sure
            ( Comparison
                ( Equal,
                  Binop (Comma, Id "x", Id "x"),
                  Binop (Comma, Id "v", Binop (Times, Id "v", ValI 2)) ),
              1 );
          Sure (Comparison (Equal, Id "x", Id "v"), 1);
        ] )
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* C U(1) -> v . |x = v * 2| * |x = v|. This is sat *)
let%expect_test _ =
  Conditioning
    ( Uniform 1,
      "v",
      Star
        [
          Sure (Comparison (Equal, Id "x", Binop (Times, Id "v", ValI 2)), 1);
          Sure (Comparison (Equal, Id "x", Id "v"), 1);
        ] )
  |> make_pspace |> print_pspace;
  [%expect
    {| mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0)]))) = 1. |}]

(* |x = y - y| * x ~ U(5) . This is unsat *)
let%expect_test _ =
  Star
    [
      Sure (Comparison (Equal, Id "x", Binop (Minus, Id "y", Id "y")), 1);
      Dist ((Id "x", 1), Uniform 5);
    ]
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* 0 ~ U(5) . This is unsat *)
let%expect_test _ =
  Dist ((ValI 0, 1), Uniform 5) |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* (y - y) ~ U(5) . This is unsat *)
let%expect_test _ =
  Dist ((Binop (Minus, Id "y", Id "y"), 1), Uniform 5)
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* |x = v| * |x != v| . This is unsat *)
let%expect_test _ =
  Star
    [
      Sure (Comparison (Equal, Id "x", Id "v"), 1);
      Sure (Comparison (NotEqual, Id "x", Id "v"), 1);
    ]
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]
