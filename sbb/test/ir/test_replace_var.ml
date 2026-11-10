(** Which occurrences a substitution reaches.

    [Expr_gen.replace_var_expr] and [subst_var_expr] used to select occurrences
    with [equal_annotated_identifier], which is structural and so distinguishes
    an [Int[10]] occurrence from an [Int[20]] one. They now use
    [Types.equal_annotated_identifier_upto_bounds], which ignores the width of
    an integer type but keeps the world index and the qualifier.

    The point is not tidiness: an occurrence a substitution fails to reach is
    left in the result as a variable that is free, and that nothing downstream
    can tell apart from a genuinely free one. In a [Distribution.Bind] body it
    becomes an unconstrained SMT constant named after the binder. *)

open Ir.Types
open Ir.Program_states
open Ir.Expr_gen
open Test_common.Build
module Show = Test_common.Show

let plus (a : pure_expr) (b : pure_expr) : pure_expr =
  binop_at Plus TInteger a b

let print_replace (x : annotated_identifier) (v : value) (e : pure_expr) : unit
    =
  replace_var_pure_expr x v e
  |> Show.or_error ~ok:(fun e' -> show_expr pp_nothing e'.expr)

(* ========================================================================== *)
(* Reached: same name, index and qualifier, differing only in integer width. *)

let%expect_test "an occurrence with a wider annotation is replaced" =
  let body =
    plus
      (var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 10)))
      (var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 20)))
  in
  print_replace
    (ident ~qualifier:VarBind "x" (TIntegerBounded (BConst 10)))
    (IntegerV 3) body;
  [%expect {| 6 |}]

let%expect_test "an occurrence with a narrower annotation is replaced" =
  let body =
    plus
      (var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 20)))
      (var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 10)))
  in
  print_replace
    (ident ~qualifier:VarBind "x" (TIntegerBounded (BConst 20)))
    (IntegerV 3) body;
  [%expect {| 6 |}]

let%expect_test "TInteger and TIntegerBounded are the same variable" =
  let body =
    plus
      (var_e ~qualifier:VarBind "x" TInteger)
      (var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 10)))
  in
  print_replace (ident ~qualifier:VarBind "x" TInteger) (IntegerV 3) body;
  [%expect {| 6 |}]

(* ========================================================================== *)
(* Not reached: the relaxation stops at the width of the type. *)

let%expect_test "a different world index is a different variable" =
  let body = plus (var_e ~idx:1 "c" TInteger) (var_e ~idx:2 "c" TInteger) in
  print_replace (ident ~idx:1 "c" TInteger) (IntegerV 3) body;
  [%expect {| 3 + c |}]

let%expect_test "a different qualifier is a different variable" =
  let body =
    plus (var_e ~qualifier:VarUniversal "x" TInteger) (var_e "x" TInteger)
  in
  print_replace (ident ~qualifier:VarUniversal "x" TInteger) (IntegerV 3) body;
  [%expect {| 3 + x |}]

let%expect_test "a different name is a different variable" =
  let body =
    plus
      (var_e ~qualifier:VarBind "x" TInteger)
      (var_e ~qualifier:VarBind "y" TInteger)
  in
  print_replace (ident ~qualifier:VarBind "x" TInteger) (IntegerV 3) body;
  [%expect {| 3 + y |}]

(* ========================================================================== *)
(* The bounds check reads the annotation passed in, not the occurrences'. *)

let%expect_test "the substituted value is checked against the given annotation"
    =
  let body = var_e ~qualifier:VarBind "x" (TIntegerBounded (BConst 20)) in
  print_replace
    (ident ~qualifier:VarBind "x" (TIntegerBounded (BConst 10)))
    (IntegerV 15) body;
  [%expect
    {| Error: Error in replacement: 15 is out of bounds for type Int[10] |}]
