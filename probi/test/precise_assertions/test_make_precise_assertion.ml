(** Tests making a precise assertion from an assertion *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Precise_assertions.Precise_assertion
open Precise_assertions.Make_precise_assertion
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
            { expr = ValR 1.0; tau = TReal },
            { expr = Id p_var; tau = TReal } );
      tau = TBoolean;
    }
  |> aoat

let v_eq : assertion =
  Pure
    {
      expr =
        Binop
          ( Equal,
            { expr = ValB false; tau = TBoolean },
            { expr = Id v_var; tau = TBoolean } );
      tau = TBoolean;
    }
  |> aoat

let true_e : typed_expr = { expr = ValB true; tau = TBoolean }

let%expect_test _ =
  let p : assertion_tree =
    Conditioning
      { eta = BernoulliI p_var; v = "v"; exprs = [ true_e ]; p = p_eq }
  in
  p |> aoat |> precise_assertion_of_assertion |> Or_error.ok_exn
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v")];
      ps = [(PrecisePure { expr = 1.00 = p; tau = Bool })] }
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
  p |> aoat |> precise_assertion_of_assertion |> Or_error.ok_exn
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v#0"); (Ber(p), "p#0")];
      ps =
      [(PrecisePure { expr = 1.00 = p; tau = Bool });
        (PrecisePure { expr = 1.00 = p#0; tau = Bool })]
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
  p |> aoat |> precise_assertion_of_assertion |> Or_error.ok_exn
  |> show_precise_assertion |> Stdlib.print_endline;
  [%expect
    {|
    { conds = [(Ber(p), "v#0"); (Ber(p), "v#1")];
      ps =
      [(PrecisePure { expr = false = v#0; tau = Bool });
        (PrecisePure { expr = false = v#1; tau = Bool })]
      }
    |}]
