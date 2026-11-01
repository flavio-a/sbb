open Ir.Types
open Ir.Expr
open Ir.Distribution
open Solver.Distr_matching.Test_hooks
open Base
open Test_common.Build
open Solver_fixtures
module Show = Test_common.Show

(* The binder is the constant "#x_pf" (renamed only to avoid capture), so these
   expectations can print it verbatim -- and they are what would catch it going
   back to a counter draw, which would cost Invert_functions' cache every hit. *)
let print_result : distribution option -> unit = Show.option show_distribution

(* ========================================================================== *)
(* push_forward *)

let tau101 = TIntegerBounded (BConst 101)
let x1 = var_e "x1" tau101
let x2 = var_e "x2" tau101
let x3 = var_e "x3" tau101

(* multiparty-sum-bluebell-conditioning-match: P owns ((x1, x2), x3) ~ mu123
   and Q wants (x1, (x2 + x3) % 101) ~ ?mu. The function is a projection of
   the first component together with a fold of the other two -- not injective,
   which is fine for a plain `e ~ mu` leaf. *)
let%expect_test
    "multiparty: (x1, (x2 + x3) % 101) as a function of (x1, x2, x3)" =
  let e1 = pair (pair x1 x2) x3 in
  let mu123 = dist_var "mu123" e1.tau in
  let target = pair x1 (binop Mod (binop Plus x2 x3) (int_e 101)) in
  push_forward ~require_injective:false ctx e1 mu123 target |> print_result;
  [%expect
    {| (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101) |}]

(* von-neumann-extractor-obiwan: P owns len (through a conditioning over mu)
   and Q wants len + 1. Injective, as the conditioning case requires. *)
let%expect_test "obiwan: len + 1 as a function of len" =
  let len = var_e "len" TInteger in
  let mu = dist_var "mu" TInteger in
  let target = binop Plus len (int_e 1) in
  push_forward ~require_injective:true ctx len mu target |> print_result;
  [%expect {| (#x_pf <- mu; #x_pf + 1) |}]

let%expect_test "a projection of an owned pair is a push-forward too" =
  (* Sound, and the reason wiring this in can match a lot: the whole pair is
     consumed to justify one of its components. *)
  let e1 = pair x1 x2 in
  let mu12 = dist_var "mu12" e1.tau in
  push_forward ~require_injective:false ctx e1 mu12 x2 |> print_result;
  [%expect {| marginal(mu12)[1] |}]

let%expect_test "the identity is the distribution itself" =
  (* Offered like any function; the caller decides whether it wants it. *)
  let mu1 = dist_var "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 x1 |> print_result;
  [%expect {| mu1 |}]

(* ========================================================================== *)
(* Cases that must not match *)

let%expect_test "a target not mentioning e1 does not match" =
  let y = var_e "y" tau101 in
  let mu1 = dist_var "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 y |> print_result;
  [%expect {| None |}]

let%expect_test "a body still mentioning a program variable is refused" =
  (* x1 + y is not a function of x1 alone: y is randomness the premise says
     nothing about. mk_bind is what catches it. *)
  let y = var_e "y" tau101 in
  let mu1 = dist_var "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 (binop Plus x1 y)
  |> print_result;
  [%expect {| None |}]

let%expect_test "a quantified variable in the body is fine" =
  (* Unlike a program variable: a universal is deterministic, so x1 + k really
     is a function of x1. *)
  let k = var_e ~qualifier:VarUniversal "k" tau101 in
  let mu1 = dist_var "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 (binop Plus x1 k)
  |> print_result;
  [%expect {| (#x_pf <- mu1; #x_pf + k) |}]

let%expect_test "require_injective rejects a non-injective function" =
  (* (x1 + x2) % 101 collapses 101 pairs onto each outcome, so it may not be
     pushed through a conditioning. Same call with the flag off succeeds. *)
  let e1 = pair x1 x2 in
  let mu12 = dist_var "mu12" e1.tau in
  let target = binop Mod (binop Plus x1 x2) (int_e 101) in
  push_forward ~require_injective:true ctx e1 mu12 target |> print_result;
  push_forward ~require_injective:false ctx e1 mu12 target |> print_result;
  [%expect
    {|
    None
    (#x_pf <- mu12; fst(#x_pf) + snd(#x_pf) % 101)
    |}]
