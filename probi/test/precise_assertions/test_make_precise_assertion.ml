(** Tests making a precise assertion from an assertion *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Precise_assertions.Precise_assertion
open Precise_assertions.Make_precise_assertion
open Test_utils
open Base

let p_var : annotated_identifier =
  {
    id = "p";
    idx = None;
    tau = { var_type = TBasic TReal; qualifier = VarUniversal };
  }

let v_var : annotated_identifier =
  {
    id = "v";
    idx = None;
    tau = { var_type = TBasic TBoolean; qualifier = VarConditioning };
  }

let p_eq : assertion =
  Pure
    {
      expr =
        Binop
          ( Equal,
            { expr = Id p_var; tau = TReal },
            { expr = ValR 1.0; tau = TReal } );
      tau = TBoolean;
    }
  |> aoat

let v_eq : assertion =
  Pure
    {
      expr =
        Binop
          ( Equal,
            { expr = Id v_var; tau = TBoolean },
            { expr = ValB false; tau = TBoolean } );
      tau = TBoolean;
    }
  |> aoat

let true_e : typed_expr = { expr = ValB true; tau = TBoolean }

let%expect_test _ =
  let p : assertion_tree =
    Conditioning
      { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = p_eq }
  in
  p |> aoat |> precise_assertion_of_assertion |> ok_exn_precise
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v")];
      ps = [(PrecisePure { expr = p = 1.00; tau = Bool })] }
    |}]

let%expect_test _ =
  let p : assertion_tree =
    Star
      [
        Conditioning
          { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = p_eq }
        |> aoat;
        Conditioning
          { eta = BernoulliI p_var; v = "p"; exprs = [ true_e ]; p = p_eq }
        |> aoat;
      ]
  in
  p |> aoat |> precise_assertion_of_assertion |> ok_exn_precise
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v@0"); (Ber(p), "p@1")];
      ps =
      [(PrecisePure { expr = p = 1.00; tau = Bool });
        (PrecisePure { expr = p@1 = 1.00; tau = Bool })]
      }
    |}]

let%expect_test _ =
  let p : assertion_tree =
    Star
      [
        Conditioning
          { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = v_eq }
        |> aoat;
        Conditioning
          { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = v_eq }
        |> aoat;
      ]
  in
  p |> aoat |> precise_assertion_of_assertion |> ok_exn_precise
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v@2"); (Ber(p), "v@3")];
      ps =
      [(PrecisePure { expr = v@2 = false; tau = Bool });
        (PrecisePure { expr = v@3 = false; tau = Bool })]
      }
    |}]
