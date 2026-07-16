open Ir.Types
open Ir.Expr
open Base

let le x1 x2 : unit =
  le_identifiers_kind x1 x2 |> Bool.to_string |> Stdlib.print_endline

let le_qualifiers q1 q2 : unit =
  let x1 =
    {
      id = "x1";
      idx = None;
      tau = { var_type = TBasic TBoolean; qualifier = q1 };
    }
  in
  let x2 =
    {
      id = "x2";
      idx = None;
      tau = { var_type = TBasic TBoolean; qualifier = q2 };
    }
  in
  le x1 x2

let%expect_test _ =
  le_qualifiers VarExistential VarProgram;
  [%expect {| true |}]

let%expect_test _ =
  le_qualifiers VarUniversal VarExistential;
  [%expect {| false |}]

let%expect_test _ =
  le_qualifiers VarUniversal VarProgram;
  [%expect {| false |}]

let%expect_test _ =
  let x1 =
    {
      id = "x";
      idx = None;
      tau = { var_type = TBasic TBoolean; qualifier = VarUniversal };
    }
  in
  let x2 =
    {
      id = "y";
      idx = None;
      tau = { var_type = TBasic TBoolean; qualifier = VarUniversal };
    }
  in
  le x1 x2;
  [%expect {| true |}]
