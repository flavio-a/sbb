(** [Smtencoding.Encode_distributions.probability_of_outcome] on a [Bind], ie.
    on a push-forward.

    The interesting property is not just the value but its *shape*: when the
    body is closed in the bound variable, every guard is settled in OCaml and
    what reaches Z3 is a plain sum over the preimage, with no [ite] at all. The
    tests print the simplified encoding so a regression in that direction shows
    up as an [ite] appearing. *)

open Ir.Types
open Ir.Program_states
open Ir.Expr_gen
open Ir.Distribution
open! Base
open Test_common.Build
open Smt_fixtures
module Show = Test_common.Show

let tau10 = TIntegerBounded (BConst 10)
let bvar : string -> basic_var_type -> pure_expr = bind_var

let print_prob (mu : distribution) (v : value) : unit =
  Smtencoding.Encode_distributions.probability_of_outcome ctx mu v
  |> Smtencoding.Smt_utils.z3_simplify_prob_expr |> Z3.Expr.to_string
  |> Show.line

(* ========================================================================== *)
(* Closed bodies: the guards all settle in OCaml. *)

let%expect_test "non-injective push-forward sums its preimage" =
  (* x <- U(5); x % 2 -- outcomes have 3 and 2 preimages, respectively *)
  let mu =
    bind_exn "x" (Uniform (BConst 5))
      (binop_at Mod (TIntegerBounded (BConst 2))
         (bvar "x" (TIntegerBounded (BConst 5)))
         (int_lit 2))
  in
  print_prob mu (IntegerV 0);
  print_prob mu (IntegerV 1);
  [%expect {|
    (/ 3.0 5.0)
    (/ 2.0 5.0)
    |}]

let%expect_test "a bijective push-forward keeps the weights" =
  (* x <- U(4); (x + 1) % 4 *)
  let mu =
    bind_exn "x" (Uniform (BConst 4))
      (binop_at Mod (TIntegerBounded (BConst 4))
         (binop_at Plus TInteger
            (bvar "x" (TIntegerBounded (BConst 4)))
            (int_lit 1))
         (int_lit 4))
  in
  print_prob mu (IntegerV 0);
  print_prob mu (IntegerV 3);
  [%expect {|
    (/ 1.0 4.0)
    (/ 1.0 4.0)
    |}]

let%expect_test "an outcome with an empty preimage has probability 0" =
  (* x <- U(10); x * 2 never takes an odd value *)
  let mu =
    bind_exn "x" (Uniform (BConst 10))
      (binop_at Times (TIntegerBounded (BConst 20)) (bvar "x" tau10) (int_lit 2))
  in
  print_prob mu (IntegerV 4);
  print_prob mu (IntegerV 5);
  [%expect {|
    (/ 1.0 10.0)
    0.0
    |}]

let%expect_test "a push-forward of a Bernoulli reweights it" =
  (* b <- Ber(0.25); not b *)
  let mu =
    bind_exn "b" (BernoulliF 0.25) (unop_at Not TBoolean (bvar "b" TBoolean))
  in
  print_prob mu (BooleanV true);
  print_prob mu (BooleanV false);
  [%expect {|
    (/ 3.0 4.0)
    (/ 1.0 4.0)
    |}]

let%expect_test "a constant body collapses onto one outcome" =
  (* x <- U(4); 1 -- the binder does not occur *)
  let mu = bind_exn "x" (Uniform (BConst 4)) (int_lit 1) in
  print_prob mu (IntegerV 1);
  print_prob mu (IntegerV 0);
  print_prob mu (IntegerV 6);
  [%expect {|
    1.0
    0.0
    0.0
    |}]

(* ========================================================================== *)
(* Open body: the guards cannot be settled, so they reach Z3 as ites. *)

let%expect_test "an open body emits a guarded sum over the whole support" =
  (* x <- U(2); (x + y) % 2, with y universal: the answer depends on y, so
     each term keeps its guard. *)
  let mu =
    bind_exn "x" (Uniform (BConst 2))
      (binop_at Mod (TIntegerBounded (BConst 2))
         (binop_at Plus TInteger
            (bvar "x" (TIntegerBounded (BConst 2)))
            (var_e ~qualifier:VarUniversal "y" TInteger))
         (int_lit 2))
  in
  print_prob mu (IntegerV 0);
  [%expect
    {|
    (let ((a!1 (ite (= (mod (+ 1 y) 2) 0) (/ 1.0 2.0) 0.0)))
      (+ (ite (= (mod y 2) 0) (/ 1.0 2.0) 0.0) a!1))
    |}]

(* ========================================================================== *)
(* Occurrences whose annotations drifted apart.

   The binder is the only variable in this body, so nothing should reach Z3 as
   a guard. It used to: replace_var_pure_expr matched occurrences with
   structural equality, so it replaced the occurrence carrying the annotation
   binder_annotation happened to pick and left the other one behind. *)

let%expect_test "drifted binder annotations still settle in OCaml" =
  (* x <- U(4); x + x, with the two occurrences annotated Int[4] and Int[8]. *)
  let body =
    binop_at Plus (TIntegerBounded (BConst 8))
      (bvar "x" (TIntegerBounded (BConst 4)))
      (bvar "x" (TIntegerBounded (BConst 8)))
  in
  let mu = bind_exn "x" (Uniform (BConst 4)) body in
  print_prob mu (IntegerV 4);
  print_prob mu (IntegerV 3);
  [%expect {|
    (/ 1.0 4.0)
    0.0
    |}]

(* ========================================================================== *)
(* Marginals, encoded as the push-forward selecting their leaves. The order of
   the index list is the order of the output, as the type says. *)

let%expect_test "a marginal honours the order of its indices" =
  (* marginal(Ber(0.5) ⊗ Ber(0.25))[1, 0] at (true, false): the Ber(0.25)
     draws true and the Ber(0.5) false. *)
  let mu = Marginal (IndepProd (BernoulliF 0.5, BernoulliF 0.25), [ 1; 0 ]) in
  print_prob mu (PairV (BooleanV true, BooleanV false));
  print_prob mu (PairV (BooleanV false, BooleanV true));
  [%expect {|
    (/ 1.0 8.0)
    (/ 3.0 8.0)
    |}]

let%expect_test "a marginal sums out the leaves it drops" =
  (* marginal(U(2) ⊗ U(3) ⊗ U(4))[2, 0]: the U(3) is summed out. *)
  let mu =
    Marginal
      ( IndepProd
          ( IndepProd (Uniform (BConst 2), Uniform (BConst 3)),
            Uniform (BConst 4) ),
        [ 2; 0 ] )
  in
  print_prob mu (PairV (IntegerV 3, IntegerV 1));
  [%expect {| (/ 1.0 8.0) |}]
