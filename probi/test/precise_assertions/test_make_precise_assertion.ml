(** Tests making a precise assertion from an assertion *)

open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Precise_assertions.Precise_assertion
open Precise_assertions.Make_precise_assertion
open Test_common.Build
open Assertion_fixtures
module Show = Test_common.Show

let p_var = ident ~qualifier:VarUniversal "p" TReal
let v_var = ident ~qualifier:VarConditioning "v" TBoolean

let p_eq : assertion =
  Pure (binop_at Equal TBoolean (id_e p_var) (real_e 1.0)) |> aoat

let v_eq : assertion =
  Pure (binop_at Equal TBoolean (id_e v_var) (bool_e false)) |> aoat

let true_e = bool_e true

let print_precise (p : assertion_tree) : unit =
  p |> aoat |> precise_assertion_of_assertion |> ok_exn_precise
  |> show_precise_assertion |> Show.line

let%expect_test _ =
  print_precise
    (Conditioning
       { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = p_eq });
  [%expect
    {|
    { conds = [(Ber(p), "v")];
      ps = [(PrecisePure { expr = p = 1.00; tau = Bool })] }
    |}]

let%expect_test _ =
  print_precise
    (Star
       [
         Conditioning
           { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = p_eq }
         |> aoat;
         Conditioning
           { eta = BernoulliI p_var; v = "p"; exprs = [ true_e ]; p = p_eq }
         |> aoat;
       ]);
  [%expect
    {|
    { conds = [(Ber(p), "v@0"); (Ber(p), "p@1")];
      ps =
      [(PrecisePure { expr = p = 1.00; tau = Bool });
        (PrecisePure { expr = p@1 = 1.00; tau = Bool })]
      }
    |}]

let%expect_test _ =
  print_precise
    (Star
       [
         Conditioning
           { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = v_eq }
         |> aoat;
         Conditioning
           { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = v_eq }
         |> aoat;
       ]);
  [%expect
    {|
    { conds = [(Ber(p), "v@2"); (Ber(p), "v@3")];
      ps =
      [(PrecisePure { expr = v@2 = false; tau = Bool });
        (PrecisePure { expr = v@3 = false; tau = Bool })]
      }
    |}]
