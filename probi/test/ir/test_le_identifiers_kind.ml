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

(* A size is never the definiendum of an equality: [le size other] is false and
   [le other size] is true for a universal, program, existential or conditioning
   variable, so the other variable always goes on the left. *)
let%expect_test _ =
  let n = size_ident "n" in
  Base.List.iter [ VarUniversal; VarProgram; VarExistential; VarConditioning ]
    ~f:(fun q ->
      let x = ident ~qualifier:q "x" TInteger in
      Show.line
        (Stdlib.string_of_bool (le_identifiers_kind n x)
        ^ " "
        ^ Stdlib.string_of_bool (le_identifiers_kind x n)));
  [%expect
    {|
    false true
    false true
    false true
    false true
    |}]
