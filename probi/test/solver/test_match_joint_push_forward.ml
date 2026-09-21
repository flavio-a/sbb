open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Solver.Match_joint_push_forward
open Base
open Test_common.Build
open Solver_fixtures
module Show = Test_common.Show

(* The binder is the constant "#x_pf" (renamed only to avoid capture), so these
   expectations can print it verbatim. *)
let print_result : (distribution * assertion list) option -> unit =
  Show.option (fun (mu, rest) ->
      Printf.sprintf "%s\nrest: %s" (show_distribution mu)
        (if List.is_empty rest then "(nothing)"
         else Ir.Printer.string_of_assertion (Star rest |> aoat)))

let flip = BernoulliF 0.5
let dist (e : typed_expr) (mu : distribution) : assertion = Dist (e, mu) |> aoat
let star (ps : assertion list) : assertion = Star ps |> aoat
let a1 = var_e "a1" TBoolean
let b1 = var_e "b1" TBoolean
let r = var_e "r" TBoolean

(* ========================================================================== *)
(* joint_push_forward *)

(* trichina-gate-fail: P owns a1, b1 and r separately and Q wants a1 ∧ b1. *)
let%expect_test "trichina: a1 ∧ b1 as a function of (a1, b1)" =
  let p = star [ dist a1 flip; dist b1 flip; dist r flip ] in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))
    rest: r ~ Ber(0.50)
    |}]

(* isw-gate-bool: five of the seven owned bits, in a pair-typed target. The
   tuple follows premise order, nested to the left. *)
let%expect_test "isw: a pair target over five leaves, in premise order" =
  let a0 = var_e "a0" TBoolean in
  let b0 = var_e "b0" TBoolean in
  let z01 = var_e "z01" TBoolean in
  let z02 = var_e "z02" TBoolean in
  let z12 = var_e "z12" TBoolean in
  let p =
    star
      [
        dist a0 flip;
        dist a1 flip;
        dist b0 flip;
        dist b1 flip;
        dist z01 flip;
        dist z02 flip;
        dist z12 flip;
      ]
  in
  let target =
    pair (binop And a0 b0)
      (binop Xor (binop Xor z01 (binop And a0 b1)) (binop And a1 b0))
  in
  joint_push_forward ctx p target |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50) ⊗ Ber(0.50) ⊗ Ber(0.50) ⊗ Ber(0.50); fst(fst(fst(fst(#x_pf)))) ∧ snd(fst(fst(#x_pf))) , snd(#x_pf) ⊕ fst(fst(fst(fst(#x_pf)))) ∧ snd(fst(#x_pf)) ⊕ snd(fst(fst(fst(#x_pf)))) ∧ snd(fst(fst(#x_pf))))
    rest: z02 ~ Ber(0.50) * z12 ~ Ber(0.50)
    |}]

let%expect_test "an owned pair serves a target mentioning one component" =
  let a = var_e "a" TBoolean in
  let b = var_e "b" TBoolean in
  let c = var_e "c" TBoolean in
  let mu_ab = dist_var "mu_ab" (TPair (TBoolean, TBoolean)) in
  let p = star [ dist (pair a b) mu_ab; dist c flip ] in
  joint_push_forward ctx p (binop Xor a c) |> print_result;
  [%expect
    {|
    (#x_pf <- mu_ab ⊗ Ber(0.50); fst(fst(#x_pf)) ⊕ snd(#x_pf))
    rest: (nothing)
    |}]

let%expect_test "sure facts about the owned variables are frame, not consumed" =
  let t = var_e "t" TBoolean in
  let p =
    star
      [
        dist a1 flip;
        Sure (binop Equal t (binop Xor a1 b1)) |> aoat;
        dist b1 flip;
      ]
  in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))
    rest: |(t = (a1 ⊕ b1))|
    |}]

let%expect_test "a quantified variable in the target is fine" =
  (* k is deterministic, so (a1 ⊕ b1) ∧ k really is a function of (a1, b1). *)
  let k = var_e ~qualifier:VarUniversal "k" TBoolean in
  let p = star [ dist a1 flip; dist b1 flip ] in
  joint_push_forward ctx p (binop And (binop Xor a1 b1) k) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ⊕ snd(#x_pf) ∧ k)
    rest: (nothing)
    |}]

(* ========================================================================== *)
(* Cases that must not match *)

let%expect_test "a single leaf is left to the ordinary push-forward" =
  let p = star [ dist (pair a1 b1) (IndepProd (flip, flip)); dist r flip ] in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect {| None |}]

let%expect_test "a target variable no leaf owns is refused" =
  (* y is randomness the premise says nothing about; mk_bind catches it. *)
  let y = var_e "y" TBoolean in
  let p = star [ dist a1 flip; dist b1 flip ] in
  joint_push_forward ctx p (binop And (binop And a1 b1) y) |> print_result;
  [%expect {| None |}]

let%expect_test "a variable owned only inside a conditioning is not (yet) used"
    =
  let v = var_e ~qualifier:VarConditioning "v" TBoolean in
  let cond =
    Conditioning { eta = flip; v = "v"; p = Sure (binop Equal b1 v) |> aoat }
    |> aoat
  in
  let p = star [ dist a1 flip; cond; dist r flip ] in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect {| None |}]

let%expect_test "a leaf over an expression the target does not contain" =
  (* (a ⊕ b) ~ flip shares a with the target, but the target is not a function
     of a ⊕ b: a survives in the body and mk_bind refuses it. *)
  let a = var_e "a" TBoolean in
  let b = var_e "b" TBoolean in
  let c = var_e "c" TBoolean in
  let p = star [ dist (binop Xor a b) flip; dist c flip ] in
  joint_push_forward ctx p (binop And a c) |> print_result;
  [%expect {| None |}]
