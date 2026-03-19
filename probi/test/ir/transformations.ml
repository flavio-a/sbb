open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Ir.Transformations
open Base

let make_star ps = Star (List.map ps ~f:aoat)
let make_and ps = And (List.map ps ~f:aoat)
let make_sure n = Sure { expr = ValI n; tau = TInteger }

let print_result (expected : assertion) (output : assertion) : string =
  if equal_assertion expected output then "true"
  else
    Printf.sprintf "Expected:\n%s\nGot:\n%s" (show_assertion expected)
      (show_assertion output)

(* Test simplify_and_star, flatten star *)
let%expect_test _ =
  let input =
    make_star
      [
        Dist ({ expr = ValI 0; tau = TInteger }, Uniform 1);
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
        Dist ({ expr = ValI 0; tau = TInteger }, Uniform 1);
        make_sure 100;
        make_sure 110;
        make_sure 111;
        make_sure 120;
        make_sure 300;
        make_sure 310;
      ]
    |> aoat ~and_star_simplified:true
  in
  print_result expected_output (simplify_and_star input) |> Stdlib.print_endline;
  [%expect {| true |}]

(* Test sure_no_and *)
let%expect_test _ =
  let dist = Dist ({ expr = ValI 0; tau = TInteger }, Uniform 1) in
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
  print_result expected_output (sure_no_and input) |> Stdlib.print_endline;
  [%expect {| true |}]

(* Test simplify_and_star, full thing *)
let%expect_test _ =
  let dist = Dist ({ expr = ValI 0; tau = TInteger }, Uniform 1) in
  let pure_true = Pure { expr = ValB true; tau = TBoolean } in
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
  print_result expected_output (input |> simplify_and_star)
  |> Stdlib.print_endline;
  [%expect {| true |}]
