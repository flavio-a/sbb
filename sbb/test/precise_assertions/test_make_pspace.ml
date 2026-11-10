(** Tests for computation of probability spaces of precise assertions *)

open Smtencoding.Encode_program_states
open Precise_assertions.Atoms
open Precise_assertions.Prob_space_t
open Assertion_fixtures
open Z3.Solver
open Base
module Show = Test_common.Show

let print_pspace (pspace : prob_space) : unit =
  let solver = Z3.Solver.mk_solver ctx None in
  let accessors, _ = make_vars_accessors ~prefix:"_u_st_" ctx vars in
  match Z3.Solver.check solver [ pspace.has_model_constraint accessors ] with
  | UNKNOWN -> Show.line "SMT solver failure"
  | UNSATISFIABLE -> Show.line "invalid resource"
  | SATISFIABLE ->
      all_atoms_of pspace.atoms
      |> List.iter ~f:(fun at ->
          Printf.sprintf "mu%s = %s" (show_atom at)
            (Z3.Expr.to_string (pspace.mu at))
          |> Show.line)

(* Probability space for a simple Dist assertion: k<1> ~ flip *)
let%expect_test _ =
  kflip |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = (/ 1.0 2.0)
    mu(AtList [(AtBase 1)]) = (/ 1.0 2.0)
  |}]

(* m<1> ~ Ber(p) *)
let%expect_test _ =
  mber |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = (+ 1.0 (* (- 1.0) p))
    mu(AtList [(AtBase 1)]) = p
  |}]

(* Probability space for a simple Dist assertion: m<1> ~ Ber(0.7) *)
let%expect_test _ =
  mber7 |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0)]) = (/ 3.0 10.0)
    mu(AtList [(AtBase 1)]) = (/ 7.0 10.0)
  |}]

(* Probability space for Pure assertion: |(c = k ^ m)<1>| *)
let%expect_test _ =
  csure |> make_pspace |> print_pspace;
  [%expect {|
    mu(AtList [(AtBase 0)]) = 1.0
  |}]

(* More involved example: (k<1> ~ flip) * (m<1> ~ Ber(0.7)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Star [ kflip; mber7; csure ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0); (AtBase 0)]) = (/ 3.0 20.0)
    mu(AtList [(AtBase 0); (AtBase 1); (AtBase 0)]) = (/ 7.0 20.0)
    mu(AtList [(AtBase 1); (AtBase 0); (AtBase 0)]) = (/ 3.0 20.0)
    mu(AtList [(AtBase 1); (AtBase 1); (AtBase 0)]) = (/ 7.0 20.0)
    |}]

(* Same but symbolic: (k<1> ~ flip) * (m<1> ~ Ber(p)) * |(c = k ^ m)<1>| *)
let%expect_test _ =
  Star [ kflip; mber; csure ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0); (AtBase 0)]) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(AtList [(AtBase 0); (AtBase 1); (AtBase 0)]) = (* (/ 1.0 2.0) p)
    mu(AtList [(AtBase 1); (AtBase 0); (AtBase 0)]) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(AtList [(AtBase 1); (AtBase 1); (AtBase 0)]) = (* (/ 1.0 2.0) p)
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
    mu(AtPair ((BooleanV false), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(AtPair ((BooleanV false), (AtList [(AtBase 1); (AtBase 0); (AtBase 0)]))) = (+ (/ 1.0 2.0) (* (- (/ 1.0 2.0)) p))
    mu(AtPair ((BooleanV true), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (* (/ 1.0 2.0) p)
    mu(AtPair ((BooleanV true), (AtList [(AtBase 1); (AtBase 0); (AtBase 0)]))) = (* (/ 1.0 2.0) p)
    |}]

(* C U(3) -> v . [0 <= v && v < 3] * |(x + y = v)<1>| * x<1> ~ U(2) *)
let%expect_test _ =
  Conditioning
    ( Uniform (BConst 3),
      "v",
      Star
        [
          Pure
            (Binop
               ( And,
                 Binop (LessOrEqual, ValI 0, Id "v"),
                 Binop (LessThan, Id "v", ValI 3) ));
          Sure (Binop (Equal, Binop (Plus, Id "x", Id "y"), Id "v"), 1);
          Dist ((Id "x", 1), Uniform (BConst 2));
        ] )
  |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (/ 1.0 6.0)
    mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = (/ 1.0 6.0)
    mu(AtPair ((IntegerV 1), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (/ 1.0 6.0)
    mu(AtPair ((IntegerV 1), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = (/ 1.0 6.0)
    mu(AtPair ((IntegerV 2), (AtList [(AtBase 0); (AtBase 0); (AtBase 0)]))) = (/ 1.0 6.0)
    mu(AtPair ((IntegerV 2), (AtList [(AtBase 0); (AtBase 0); (AtBase 1)]))) = (/ 1.0 6.0)
    |}]

(* Somewhat unexpected example: m<1> ~ Ber(p) * m<1> ~ Ber(p) is, in fact,
   satisfiable because it's for some value of p, not all of them *)
let%expect_test _ =
  Star [ mber; mber ] |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtList [(AtBase 0); (AtBase 0)]) = (* (+ 1.0 (* (- 1.0) p)) (+ 1.0 (* (- 1.0) p)))
    mu(AtList [(AtBase 0); (AtBase 1)]) = (* p (+ 1.0 (* (- 1.0) p)))
    mu(AtList [(AtBase 1); (AtBase 0)]) = (* p (+ 1.0 (* (- 1.0) p)))
    mu(AtList [(AtBase 1); (AtBase 1)]) = (* p p)
    |}]

(* C U(2) -> v . |(x, x) = (v, v * 2)| * |x = v|. This is unsat *)
let%expect_test _ =
  Conditioning
    ( Uniform (BConst 2),
      "v",
      Star
        [
          Sure
            ( Binop
                ( Equal,
                  Binop (Comma, Id "x", Id "x"),
                  Binop (Comma, Id "v", Binop (Times, Id "v", ValI 2)) ),
              1 );
          Sure (Binop (Equal, Id "x", Id "v"), 1);
        ] )
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* C U(1) -> v . |x = v * 2| * |x = v|. This is sat *)
let%expect_test _ =
  Conditioning
    ( Uniform (BConst 1),
      "v",
      Star
        [
          Sure (Binop (Equal, Id "x", Binop (Times, Id "v", ValI 2)), 1);
          Sure (Binop (Equal, Id "x", Id "v"), 1);
        ] )
  |> make_pspace |> print_pspace;
  [%expect
    {|
    mu(AtPair ((IntegerV 0), (AtList [(AtBase 0); (AtBase 0)]))) = 1.0
    |}]

(* |x = y - y| * x ~ U(5) . This is unsat *)
let%expect_test _ =
  Star
    [
      Sure (Binop (Equal, Id "x", Binop (Minus, Id "y", Id "y")), 1);
      Dist ((Id "x", 1), Uniform (BConst 5));
    ]
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* 0 ~ U(5) . This is unsat *)
let%expect_test _ =
  Dist ((ValI 0, 1), Uniform (BConst 5)) |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* (y - y) ~ U(5) . This is unsat *)
let%expect_test _ =
  Dist ((Binop (Minus, Id "y", Id "y"), 1), Uniform (BConst 5))
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]

(* |x = v| * |x != v| . This is unsat *)
let%expect_test _ =
  Star
    [
      Sure (Binop (Equal, Id "x", Id "v"), 1);
      Sure (Binop (NotEqual, Id "x", Id "v"), 1);
    ]
  |> make_pspace |> print_pspace;
  [%expect {|
    invalid resource
    |}]
