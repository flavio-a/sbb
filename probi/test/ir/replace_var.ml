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
open Base

let print_endline = Stdlib.print_endline

let var (id : string) ?(idx : int option) (qualifier : var_qualifier)
    (tau : basic_var_type) : annotated_identifier =
  { id; idx; tau = { var_type = TBasic tau; qualifier } }

let occ (x : annotated_identifier) : pure_expr =
  {
    expr = Id x;
    tau =
      (match x.tau.var_type with TBasic t -> t | _ -> failwith "fix the test");
  }

let plus (a : pure_expr) (b : pure_expr) : pure_expr =
  { expr = Binop (Plus, a, b); tau = TInteger }

let print_replace (x : annotated_identifier) (v : value) (e : pure_expr) : unit
    =
  match replace_var_pure_expr x v e with
  | Ok e' -> show_expr pp_nothing e'.expr |> print_endline
  | Error err -> print_endline ("Error: " ^ Error.to_string_hum err)

(* ========================================================================== *)
(* Reached: same name, index and qualifier, differing only in integer width. *)

let%expect_test "an occurrence with a wider annotation is replaced" =
  let body =
    plus
      (occ (var "x" VarBind (TIntegerBounded 10)))
      (occ (var "x" VarBind (TIntegerBounded 20)))
  in
  print_replace (var "x" VarBind (TIntegerBounded 10)) (IntegerV 3) body;
  [%expect {| 6 |}]

let%expect_test "an occurrence with a narrower annotation is replaced" =
  let body =
    plus
      (occ (var "x" VarBind (TIntegerBounded 20)))
      (occ (var "x" VarBind (TIntegerBounded 10)))
  in
  print_replace (var "x" VarBind (TIntegerBounded 20)) (IntegerV 3) body;
  [%expect {| 6 |}]

let%expect_test "TInteger and TIntegerBounded are the same variable" =
  let body =
    plus
      (occ (var "x" VarBind TInteger))
      (occ (var "x" VarBind (TIntegerBounded 10)))
  in
  print_replace (var "x" VarBind TInteger) (IntegerV 3) body;
  [%expect {| 6 |}]

(* ========================================================================== *)
(* Not reached: the relaxation stops at the width of the type. *)

let%expect_test "a different world index is a different variable" =
  let body =
    plus
      (occ (var "c" ~idx:1 VarProgram TInteger))
      (occ (var "c" ~idx:2 VarProgram TInteger))
  in
  print_replace (var "c" ~idx:1 VarProgram TInteger) (IntegerV 3) body;
  [%expect {| 3 + c |}]

let%expect_test "a different qualifier is a different variable" =
  let body =
    plus
      (occ (var "x" VarUniversal TInteger))
      (occ (var "x" VarProgram TInteger))
  in
  print_replace (var "x" VarUniversal TInteger) (IntegerV 3) body;
  [%expect {| 3 + x |}]

let%expect_test "a different name is a different variable" =
  let body =
    plus (occ (var "x" VarBind TInteger)) (occ (var "y" VarBind TInteger))
  in
  print_replace (var "x" VarBind TInteger) (IntegerV 3) body;
  [%expect {| 3 + y |}]

(* ========================================================================== *)
(* The bounds check reads the annotation passed in, not the occurrences'. *)

let%expect_test "the substituted value is checked against the given annotation"
    =
  let body = occ (var "x" VarBind (TIntegerBounded 20)) in
  print_replace (var "x" VarBind (TIntegerBounded 10)) (IntegerV 15) body;
  [%expect
    {| Error: Error in replacement: 15 is out of bounds for type Int[10] |}]
