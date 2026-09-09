open Ir.Types
open Ir.Expr
open Test_common.Build
module Show = Test_common.Show

let le x1 x2 : unit = le_identifiers_kind x1 x2 |> Show.bool

let le_qualifiers q1 q2 : unit =
  le (ident ~qualifier:q1 "x1" TBoolean) (ident ~qualifier:q2 "x2" TBoolean)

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
  le
    (ident ~qualifier:VarUniversal "x" TBoolean)
    (ident ~qualifier:VarUniversal "y" TBoolean);
  [%expect {| true |}]
