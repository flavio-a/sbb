open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Ir.Transformations
open Base

let make_star ps = Star (List.map ps ~f:aoat)
let make_star_n ps = Star (List.map ps ~f:(aoat ~and_star_simplified:true))
let make_and ps = And (List.map ps ~f:aoat)
let make_and_n ps = And (List.map ps ~f:(aoat ~and_star_simplified:true))
let make_sure n = Sure { expr = ValI n; tau = TInteger }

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
    make_star_n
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
  equal_assertion expected_output (simplify_and_star input)
  |> Bool.to_string |> Stdlib.print_endline;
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
    make_star_n
      [ make_and_n [ dist; dist ]; make_sure 100; make_sure 110; make_sure 200 ]
    |> aoat ~and_star_simplified:true
  in
  equal_assertion expected_output (sure_no_and input)
  |> Bool.to_string |> Stdlib.print_endline;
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
    make_star_n
      [
        make_and_n [ dist; dist; dist ];
        make_sure 100;
        make_sure 110;
        make_sure 200;
      ]
    |> aoat ~and_star_simplified:true
  in
  equal_assertion expected_output (input |> simplify_and_star)
  |> Bool.to_string |> Stdlib.print_endline;
  [%expect {| true |}]
