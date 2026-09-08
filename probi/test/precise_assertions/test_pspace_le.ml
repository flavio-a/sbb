(** Tests for computation of probability spaces of precise assertions *)

open Precise_assertions
open Test_utils
open Base

let solver = Z3.Solver.mk_simple_solver ctx

let print_res = function
  | Z3.Solver.UNSATISFIABLE -> print "entails"
  | Z3.Solver.UNKNOWN -> print "unknown"
  | Z3.Solver.SATISFIABLE -> print "not entails"

let print_le_wrapped_vars vars p q =
  let p_pspace = make_pspace_vars vars p in
  let q_pspace = make_pspace_vars vars q in
  Z3.Solver.push solver;
  let res = Pspace_ordering.le ctx solver vars p_pspace q_pspace in
  Z3.Solver.pop solver 1;
  print_res res

let print_le_wrapped p q =
  let p_pspace = make_pspace_vars vars p in
  let q_pspace = make_pspace_p vars q in
  Z3.Solver.push solver;
  let res = Pspace_ordering.le ctx solver vars p_pspace q_pspace in
  Z3.Solver.pop solver 1;
  print_res res

(* Reflexivity *)
let%expect_test _ =
  print_le_wrapped kflip kflip;
  [%expect {| entails |}]

(* Unrelated spaces *)
let%expect_test _ =
  print_le_wrapped kflip cflip;
  [%expect {| not entails |}]

(* Trivial inclusion *)
let%expect_test _ =
  print_le_wrapped kflip (Star [ kflip; cflip ]);
  [%expect {| entails |}]

(* One-time pad unary
   (k ~ flip) * (m ~ Ber(0.7)) * |(c = k ^ m)|  ⊢  (m ~ Ber(0.7)) * (c ~ flip) *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cflip ]) (Star [ kflip; mber7; csure ]);
  [%expect {| entails |}]

(* Same as above but the probabilities don't match *)
let%expect_test _ =
  print_le_wrapped (Star [ mber7; cber6 ]) (Star [ kflip; mber7; csure ]);
  [%expect {| not entails |}]

(* Same as above but symbolic (m ~ Ber(p)) *)
let%expect_test _ =
  print_le_wrapped (Star [ mber; cflip ]) (Star [ kflip; mber; csure ]);
  [%expect {| entails |}]

(* OTP but we don't have ownership of m so it doesn't work *)
let%expect_test _ =
  print_le_wrapped (Star [ cflip ]) (Star [ kflip; csure ]);
  [%expect {| not entails |}]

(* This is roughly C-UNIT-R.
   (k ~ flip) * (m ~ Ber(p)) * |(c = k ^ m)|
    ⊣⊢
   C Ber(p) -> mv . (k ~ flip) * |(m = mv)| * |(c = k ^ m)|   *)
let%expect_test _ =
  let p : Ast.Syntax.assertion = Star [ kflip; mber; csure ] in
  let q : Ast.Syntax.assertion =
    Conditioning (BernoulliI "p", "mv", Star [ kflip; mvequal; csure ])
  in
  print_le_wrapped p q;
  print " - ";
  print_le_wrapped q p;
  [%expect {| entails - entails |}]

(* C Ber(p) -> b . |b = true| ⊣⊢ [p = 1]  *)
let%expect_test _ =
  let p : Ast.Syntax.assertion =
    Conditioning
      (BernoulliI "p", "b", Sure (Binop (Equal, Id "b", ValB true), 1))
  in
  let q : Ast.Syntax.assertion = Pure (Binop (Equal, Id "p", ValR 1.0)) in
  print_le_wrapped p q;
  print " - ";
  print_le_wrapped q p;
  [%expect {| entails - entails |}]

(* bp := Ber(p)
   (m ~ bp) * (m ~ bp) * (m ~ bp)  ⊣⊢  (m ~ bp) * [(p = 0) \/ p = 1] *)
let%expect_test _ =
  let p : Ast.Syntax.assertion = Star [ mber; mber; mber ] in
  let q : Ast.Syntax.assertion = Star [ mber; purep01 ] in
  print_le_wrapped p q;
  print " - ";
  print_le_wrapped q p;
  [%expect {| entails - entails |}]

(* Degenerate Bernoullis, whose support holds a single boolean.

   These entailments are decided entirely by the atom<->value map of a leaf
   probability space, and that map only has one value to get right here: for
   Ber(1) the single atom is *true*, for Ber(0) it is *false*. Every other
   distribution in this file has both booleans in its support, where the map is
   symmetric and a mistake in it is invisible. See test_leaf_prob_space.ml for
   the same cases pinned one leaf at a time. *)

(* c ~ Ber(1) ⊢ |(c = true)|, but not |(c = false)| *)
let%expect_test _ =
  print_le_wrapped_vars vars csure_true cber1;
  print " - ";
  print_le_wrapped_vars vars csure_false cber1;
  [%expect {| entails - not entails |}]

(* c ~ Ber(0) ⊢ |(c = false)|, but not |(c = true)| *)
let%expect_test _ =
  print_le_wrapped_vars vars csure_false cber0;
  print " - ";
  print_le_wrapped_vars vars csure_true cber0;
  [%expect {| entails - not entails |}]

(* The two are not interchangeable in either direction. Both used to be
   "entails": Ber(1) was read as "c = false with probability 1", which is what
   Ber(0) really says. *)
let%expect_test _ =
  print_le_wrapped_vars vars cber0 cber1;
  print " - ";
  print_le_wrapped_vars vars cber1 cber0;
  [%expect {| not entails - not entails |}]

(* Neither is interchangeable with a fair coin, in either direction *)
let%expect_test _ =
  print_le_wrapped_vars vars cflip cber1;
  print " - ";
  print_le_wrapped_vars vars cber1 cflip;
  [%expect {| not entails - not entails |}]

(* private information retrieval - uniformity. It's an and, so we check the two
   entailments one after the other *)
let%expect_test _ =
  let tau_boolbool : Ast.Syntax.syntax_basic_type = Pair (Boolean, Boolean) in
  let vars =
    [
      ("i0", { var_type = Basic Boolean; qualifier = VarProgram });
      ("i1", { var_type = Basic Boolean; qualifier = VarProgram });
      ("q00", { var_type = Basic Boolean; qualifier = VarProgram });
      ("q01", { var_type = Basic Boolean; qualifier = VarProgram });
      ("q10", { var_type = Basic Boolean; qualifier = VarProgram });
      ("q11", { var_type = Basic Boolean; qualifier = VarProgram });
      ("a00", { var_type = Basic Boolean; qualifier = VarProgram });
      ("a01", { var_type = Basic Boolean; qualifier = VarProgram });
      ("a10", { var_type = Basic Boolean; qualifier = VarProgram });
      ("a11", { var_type = Basic Boolean; qualifier = VarProgram });
      ("d0", { var_type = Basic Boolean; qualifier = VarProgram });
      ("d1", { var_type = Basic Boolean; qualifier = VarProgram });
      ("mui", { var_type = Distribution tau_boolbool; qualifier = VarUniversal });
    ]
    |> Ir_of_ast.Types.convert_variables_types |> Or_error.ok_exn |> fst
  in

  (* (((i0, i1){1} ~ mui))
   * C flip -> v0 . (|(q00 = v0){1}| * |(q10 = v0 ^ i0){1}| * |(a00 = v0 /\ d0){1}|)
   * C flip -> v1 . (|(q01 = v1){1}| * |(q11 = v1 ^ i1){1}| * |(a01 = v1 /\ d1){1}|) *)
  let p : Ast.Syntax.assertion =
    Star
      [
        Dist ((Binop (Comma, Id "i0", Id "i1"), 1), Id "mui");
        Conditioning
          ( flip,
            "v0",
            Star
              [
                sure_eq (Id "q00") (Id "v0");
                sure_xor "q10" "v0" "i0";
                sure_eq (Id "a00") (Binop (And, Id "v0", Id "d0"));
              ] );
        Conditioning
          ( flip,
            "v1",
            Star
              [
                sure_eq (Id "q01") (Id "v1");
                sure_xor "q11" "v1" "i1";
                sure_eq (Id "a01") (Binop (And, Id "v1", Id "d1"));
              ] );
      ]
  in
  (* ((q00{1} ~ flip) * (q01{1} ~ flip)) *)
  let q1 : Ast.Syntax.assertion =
    Star [ Dist ((Id "q00", 1), flip); Dist ((Id "q01", 1), flip) ]
  in
  (* ((q10{1} ~ flip) * (q11{1} ~ flip)) *)
  let q2 : Ast.Syntax.assertion =
    Star [ Dist ((Id "q10", 1), flip); Dist ((Id "q11", 1), flip) ]
  in
  (* ((q10{1} ~ flip) * (q11{1} ~ Ber(0.7))) *)
  let q3 : Ast.Syntax.assertion =
    Star [ Dist ((Id "q00", 1), flip); Dist ((Id "q01", 1), BernoulliF 0.7) ]
  in
  print_le_wrapped_vars vars q1 p;
  print " - ";
  print_le_wrapped_vars vars q2 p;
  print " - ";
  print_le_wrapped_vars vars q3 p;
  [%expect {| entails - entails - not entails |}]
