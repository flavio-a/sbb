open Ir.Distribution
open Ir.Assertions
open Ir.Transformations
open Test_common.Build
open Base
module Show = Test_common.Show

let make_star ps = Star (List.map ps ~f:aoat)
let make_and ps = And (List.map ps ~f:aoat)
let make_sure n = Sure (int_e n)

(* [|v = e|], the body making [e] partition a conditioning on [v] *)
let alias (v : string) (e : Ir.Expr.typed_expr) : assertion =
  Sure (binop_at Equal TBoolean (var_e ~qualifier:VarConditioning v e.tau) e)
  |> aoat

(** Prints [true] when the transformation produced what was expected, and both
    assertions otherwise, so a failure says how they differ. *)
let check_equal (expected : assertion) (output : assertion) : unit =
  (if equal_assertion expected output then "true"
   else
     Printf.sprintf "Expected:\n%s\nGot:\n%s" (show_assertion expected)
       (show_assertion output))
  |> Show.line

(* Test simplify_and_star, flatten star *)
let%expect_test _ =
  let input =
    make_star
      [
        Dist (int_e 0, Uniform (BConst 1));
        make_star
          [
            make_sure 100;
            make_star [ make_sure 110; make_sure 111 ];
            make_sure 120;
          ];
        make_star [];
        make_star [ make_sure 300; make_sure 310 ];
      ]
    |> aoat
  in
  let expected_output =
    make_star
      [
        Dist (int_e 0, Uniform (BConst 1));
        make_sure 100;
        make_sure 110;
        make_sure 111;
        make_sure 120;
        make_sure 300;
        make_sure 310;
      ]
    |> aoat ~and_star_simplified:true
  in
  check_equal expected_output (simplify_and_star input);
  [%expect {| true |}]

(* Test sure_no_and *)
let%expect_test _ =
  let dist = Dist (int_e 0, Uniform (BConst 1)) in
  let input =
    make_and
      [
        dist;
        make_star [ make_sure 100; make_and [ make_sure 110; dist ] ];
        make_star [ make_sure 200 ];
      ]
    |> aoat
  in
  let expected_output =
    make_star
      [ make_and [ dist; dist ]; make_sure 100; make_sure 110; make_sure 200 ]
    |> aoat ~and_star_simplified:true
  in
  check_equal expected_output (sure_no_and input);
  [%expect {| true |}]

(* Test simplify_and_star, full thing *)
let%expect_test _ =
  let dist = Dist (int_e 0, Uniform (BConst 1)) in
  let pure_true = Pure (bool_e true) in
  let input =
    make_star
      [
        make_and
          [
            dist;
            make_star [ make_and [ dist; pure_true ] ];
            make_star [ make_and [ make_and [ dist ] ]; pure_true ];
          ];
        make_sure 100;
        make_sure 110;
        make_sure 200;
      ]
    |> aoat
  in
  let expected_output =
    make_star
      [
        make_and [ dist; dist; dist ];
        make_sure 100;
        make_sure 110;
        make_sure 200;
      ]
    |> aoat ~and_star_simplified:true
  in
  check_equal expected_output (input |> simplify_and_star);
  [%expect {| true |}]

(* ========================================================================== *)
(* split_indep_prod *)

(* Printed rather than compared against a hand-built expected assertion: what
   these tests are about is the shape the rewrite produces, and the projections
   it does or does not simplify away, which reads better spelled out. The
   trailing flag is what the normalizing step fires on. *)
let print_split (p : assertion) : unit =
  let p', fired = split_indep_prod p in
  Printf.sprintf "%s   [fired: %b]" (Ir.Printer.string_of_assertion p') fired
  |> Show.line

let x1 = var_e "x1" TBoolean
let x2 = var_e "x2" (TIntegerBounded (BConst 10))
let x3 = var_e "x3" TBoolean
let flip = BernoulliF 0.5
let unif10 = Uniform (BConst 10)

let%expect_test "a literal pair splits, and the projections simplify away" =
  Dist (pair x1 x2, IndepProd (flip, unif10)) |> aoat |> print_split;
  [%expect {| x1 ~ Ber(0.50) * x2 ~ U(10)   [fired: true] |}]

let%expect_test "an opaque pair-typed variable splits into fst/snd" =
  let q = var_e "q" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  Dist (q, IndepProd (flip, unif10)) |> aoat |> print_split;
  [%expect {| fst(q) ~ Ber(0.50) * snd(q) ~ U(10)   [fired: true] |}]

let%expect_test "a nested IndepProd splits all the way down" =
  Dist (pair x1 (pair x2 x3), IndepProd (flip, IndepProd (unif10, flip)))
  |> aoat |> print_split;
  [%expect {| x1 ~ Ber(0.50) * x2 ~ U(10) * x3 ~ Ber(0.50)   [fired: true] |}]

let%expect_test "fires under Exist, under Star, and in a Conditioning's body" =
  let leaf = Dist (pair x1 x2, IndepProd (flip, unif10)) |> aoat in
  Exist ("mu", TDistribution TBoolean, leaf) |> aoat |> print_split;
  [%expect
    {| ∃ mu : Distr(Bool) . (x1 ~ Ber(0.50) * x2 ~ U(10))   [fired: true] |}];
  make_star [ Sure (bool_e true); leaf.p ] |> aoat |> print_split;
  [%expect {| |true| * x1 ~ Ber(0.50) * x2 ~ U(10)   [fired: true] |}];
  Conditioning { eta = flip; v = "v"; p = Star [ alias "v" x1; leaf ] |> aoat }
  |> aoat |> print_split;
  [%expect
    {| C Ber(0.50) -> v . (|(v = x1)| * x1 ~ Ber(0.50) * x2 ~ U(10))   [fired: true] |}]

let%expect_test "a Conditioning's own eta is left alone" =
  (* Out of scope: the equivalent move nests two conditionings, and unlike [*]
     their order matters to the solver. See TODO.md. *)
  Conditioning
    { eta = IndepProd (flip, unif10); v = "v"; p = alias "v" (pair x1 x2) }
  |> aoat |> print_split;
  [%expect
    {| C Ber(0.50) ⊗ U(10) -> v . (|(v = (x1 , x2))|)   [fired: false] |}]

let%expect_test "shapes other than IndepProd do not fire" =
  let mu = dist_var "mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  Dist (pair x1 x2, mu) |> aoat |> print_split;
  [%expect {| (x1 , x2) ~ mu   [fired: false] |}];
  Dist
    ( pair x1 x2,
      dist_var ~qualifier:VarExistential "?mu"
        (TPair (TBoolean, TIntegerBounded (BConst 10))) )
  |> aoat |> print_split;
  [%expect {| (x1 , x2) ~ ?mu   [fired: false] |}];
  Dist (pair x1 x2, Marginal (mu, [ 0; 1 ])) |> aoat |> print_split;
  [%expect {| (x1 , x2) ~ marginal(mu)[0, 1]   [fired: false] |}];
  Dist (x2, unif10) |> aoat |> print_split;
  [%expect {| x2 ~ U(10)   [fired: false] |}]
