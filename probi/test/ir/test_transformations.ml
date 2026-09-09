open Ir.Distribution
open Ir.Assertions
open Ir.Transformations
open Test_common.Build
open Base
module Show = Test_common.Show

let make_star ps = Star (List.map ps ~f:aoat)
let make_and ps = And (List.map ps ~f:aoat)
let make_sure n = Sure (int_e n)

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
        Dist (int_e 0, Uniform 1);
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
        Dist (int_e 0, Uniform 1);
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
  let dist = Dist (int_e 0, Uniform 1) in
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
  let dist = Dist (int_e 0, Uniform 1) in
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
