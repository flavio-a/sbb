open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Solver.Distr_matching.Test_hooks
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

(* trichina-gate: P owns a1, b1 and r separately and Q wants a1 ∧ b1. *)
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
(* Tuples of the leaves: the product, in the target's shape *)

let%expect_test "the tuple of the leaves in premise order is their product" =
  let p = star [ dist a1 flip; dist b1 (BernoulliF 0.25); dist r flip ] in
  joint_push_forward ctx p (pair a1 b1) |> print_result;
  [%expect {|
    Ber(0.50) ⊗ Ber(0.25)
    rest: r ~ Ber(0.50)
    |}]

let%expect_test "a permuted tuple is the product in the target's order" =
  let p = star [ dist a1 flip; dist b1 (BernoulliF 0.25) ] in
  joint_push_forward ctx p (pair b1 a1) |> print_result;
  [%expect {|
    Ber(0.25) ⊗ Ber(0.50)
    rest: (nothing)
    |}]

let%expect_test "a re-nested tuple is the product in the target's nesting" =
  let p =
    star
      [ dist a1 flip; dist b1 (BernoulliF 0.25); dist r (Uniform (BConst 2)) ]
  in
  joint_push_forward ctx p (pair a1 (pair b1 r)) |> print_result;
  [%expect {|
    Ber(0.50) ⊗ Ber(0.25) ⊗ U(2)
    rest: (nothing)
    |}]

let%expect_test "an owned pair is one component of the product" =
  let b = var_e "b" TBoolean in
  let c = var_e "c" TBoolean in
  let mu_bc = dist_var "mu_bc" (TPair (TBoolean, TBoolean)) in
  let p = star [ dist a1 flip; dist (pair b c) mu_bc ] in
  joint_push_forward ctx p (pair a1 (pair b c)) |> print_result;
  [%expect {|
    Ber(0.50) ⊗ mu_bc
    rest: (nothing)
    |}]

let%expect_test "a tuple with a leaf twice is correlated: a push-forward" =
  let p = star [ dist a1 flip; dist b1 flip ] in
  joint_push_forward ctx p (pair a1 (pair b1 a1)) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) , snd(#x_pf) , fst(#x_pf))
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

let%expect_test "a leaf over an expression the target does not contain" =
  (* (a ⊕ b) ~ flip shares a with the target, but the target is not a function
     of a ⊕ b: a survives in the body and mk_bind refuses it. *)
  let a = var_e "a" TBoolean in
  let b = var_e "b" TBoolean in
  let c = var_e "c" TBoolean in
  let p = star [ dist (binop Xor a b) flip; dist c flip ] in
  joint_push_forward ctx p (binop And a c) |> print_result;
  [%expect {| None |}]

(* ========================================================================== *)
(* Premise conditionings *)

(* [C eta -> v . |e1 = v| * ... * |en = v| * body] *)
let conditioning ?(body = []) (eta : distribution) (aliases : typed_expr list) :
    assertion =
  let tau = output_type_of_distribution eta in
  let v = var_e ~qualifier:VarConditioning "v" tau in
  Conditioning
    {
      eta;
      v = "v";
      p =
        star
          (List.map aliases ~f:(fun e -> Sure (binop Equal e v) |> aoat) @ body);
    }
  |> aoat

let%expect_test "a conditioning fills a slot through its partition expression" =
  (* b1 is owned through C flip -> v . |b1 = v|, and consumed with it: the
     rest of the body goes too, it is not a frame. *)
  let t = var_e "t" TBoolean in
  let v = var_e ~qualifier:VarConditioning "v" TBoolean in
  let cond =
    conditioning flip [ b1 ] ~body:[ Sure (binop Equal t (unop Not v)) |> aoat ]
  in
  let p = star [ dist a1 flip; cond; dist r flip ] in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))
    rest: r ~ Ber(0.50)
    |}]

let%expect_test "two partition expressions of one conditioning share a slot" =
  (* c and d are the same sample of flip, so both read as snd x: the target is
     a function of (a1, v), correlated as the premise says, and not of a
     three-component tuple. *)
  let c = var_e "c" TBoolean in
  let d = var_e "d" TBoolean in
  let p = star [ dist a1 flip; conditioning flip [ c; d ] ] in
  joint_push_forward ctx p (binop And a1 (binop Xor c d)) |> print_result;
  joint_push_forward ctx p (binop And a1 (binop And c d)) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf) ⊕ snd(#x_pf))
    rest: (nothing)
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf) ∧ snd(#x_pf))
    rest: (nothing)
    |}]

let%expect_test "a pair partition expression serves a component mention" =
  (* |fst v = x1| * |snd v = x2| reassembles into the alias (x1, x2); the
     target mentions x1 alone and reads it as fst, so the factor of eta behind
     x2 is pruned from the source. *)
  let x1 = var_e "x1" TBoolean in
  let x2 = var_e "x2" TBoolean in
  let v = var_e ~qualifier:VarConditioning "v" (TPair (TBoolean, TBoolean)) in
  let cond =
    Conditioning
      {
        eta = IndepProd (flip, flip);
        v = "v";
        p =
          star
            [
              Sure (binop Equal (fst_e v) x1) |> aoat;
              Sure (binop Equal (snd_e v) x2) |> aoat;
            ];
      }
    |> aoat
  in
  let p = star [ dist a1 flip; cond ] in
  joint_push_forward ctx p (binop And a1 x1) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))
    rest: (nothing)
    |}];
  (* The tuple of the leaves, the conditioning's through its alias: the
     product, eta included as a whole. *)
  joint_push_forward ctx p (pair (pair x1 x2) a1) |> print_result;
  [%expect {|
    Ber(0.50) ⊗ Ber(0.50) ⊗ Ber(0.50)
    rest: (nothing)
    |}]

let%expect_test
    "a conditioning whose partition expressions miss the target is frame" =
  let c = var_e "c" TBoolean in
  let p = star [ dist a1 flip; conditioning flip [ c ]; dist b1 flip ] in
  joint_push_forward ctx p (binop And a1 b1) |> print_result;
  [%expect
    {|
    (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))
    rest: C Ber(0.50) -> v . (|(c = v)|)
    |}]

let%expect_test
    "a conditioning alone is left to the ordinary conditioning match" =
  let c = var_e "c" TBoolean in
  let d = var_e "d" TBoolean in
  let p = star [ conditioning flip [ c; d ]; dist r flip ] in
  joint_push_forward ctx p (binop And c d) |> print_result;
  [%expect {| None |}]

let%expect_test "a variable owned only by the body of a conditioning is refused"
    =
  (* |t = ¬v| is a reading of t over v, not a partition expression: this rule
     does not go through the body's equations, so t is not owned here. *)
  let t = var_e "t" TBoolean in
  let v = var_e ~qualifier:VarConditioning "v" TBoolean in
  let cond =
    conditioning flip [ b1 ] ~body:[ Sure (binop Equal t (unop Not v)) |> aoat ]
  in
  let p = star [ dist a1 flip; cond ] in
  joint_push_forward ctx p (binop And a1 t) |> print_result;
  [%expect {| None |}]
