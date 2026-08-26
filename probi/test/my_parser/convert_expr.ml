(** Tests conversion of AST expressions to IR *)

open Ast.Syntax
open Ir.Types
open Ir.Expr
open Base

let compare_expected (expected : Ir.Expr.typed_expr)
    (v : Ir.Expr.typed_expr Or_error.t) : unit =
  match v with
  | Ok v ->
      (if equal_typed_expr expected v then "ok"
       else "mismatch: got " ^ show_typed_expr v)
      |> Stdlib.print_endline
  | Error e -> Stdlib.print_endline (Error.to_string_hum e)

let print_error (v : Ir.Expr.typed_expr Or_error.t) : unit =
  match v with
  | Ok v -> Stdlib.print_endline ("unexpected success: " ^ show_typed_expr v)
  | Error e -> Stdlib.print_endline (Error.to_string_hum e)

let tau_varprob = { var_type = TBasic TReal; qualifier = VarUniversal }

let%expect_test _ =
  let vars : variables_environment = [ ("p", tau_varprob) ] in
  let expr : syntax_expr = Binop (NotEqual, ValR 0.0, Id "p") in
  let expected : typed_expr =
    {
      tau = TBoolean;
      expr =
        Binop
          ( NotEqual,
            { tau = TReal; expr = ValR 0.0 },
            {
              tau = TReal;
              expr = Id { id = "p"; tau = tau_varprob; idx = None };
            } );
    }
  in
  Ir_of_ast.Expr.convert_expr vars None expr |> compare_expected expected;
  [%expect {| ok |}]

(* Pairs and comma *)
let%expect_test _ =
  let tau_pair : basic_var_type = TPair (TBoolean, TInteger) in
  let tau_q = { var_type = TBasic tau_pair; qualifier = VarProgram } in
  let vars : variables_environment = [ ("q", tau_q) ] in
  let expr : syntax_expr =
    Binop (Equal, Binop (Comma, ValB true, ValI 42), Id "q")
  in
  let expected : typed_expr =
    {
      tau = TBoolean;
      expr =
        Binop
          ( Equal,
            {
              tau = tau_pair;
              expr =
                Binop
                  ( Comma,
                    { tau = TBoolean; expr = ValB true },
                    { tau = TInteger; expr = ValI 42 } );
            },
            { tau = tau_pair; expr = Id { id = "q"; tau = tau_q; idx = None } }
          );
    }
  in
  Ir_of_ast.Expr.convert_expr vars None expr |> compare_expected expected;
  [%expect {| ok |}]

(* Ternary op with a comparison as the guard *)
let%expect_test _ =
  let vars : variables_environment =
    [
      ("x", { var_type = TBasic TInteger; qualifier = VarProgram });
      ("a", { var_type = TBasic TInteger; qualifier = VarProgram });
      ("b", { var_type = TBasic TInteger; qualifier = VarProgram });
    ]
  in
  let expr : syntax_expr =
    TernaryOp (Binop (Equal, Id "x", ValI 2), Id "a", Id "b")
  in
  let tau_x = { var_type = TBasic TInteger; qualifier = VarProgram } in
  let expected : typed_expr =
    {
      tau = TInteger;
      expr =
        TernaryOp
          ( {
              tau = TBoolean;
              expr =
                Binop
                  ( Equal,
                    {
                      tau = TInteger;
                      expr = Id { id = "x"; tau = tau_x; idx = None };
                    },
                    { tau = TInteger; expr = ValI 2 } );
            },
            { tau = TInteger; expr = Id { id = "a"; tau = tau_x; idx = None } },
            { tau = TInteger; expr = Id { id = "b"; tau = tau_x; idx = None } }
          );
    }
  in
  Ir_of_ast.Expr.convert_expr vars None expr |> compare_expected expected;
  [%expect {| ok |}]

(* Ternary op: the guard must be boolean *)
let%expect_test _ =
  let vars : variables_environment =
    [ ("x", { var_type = TBasic TInteger; qualifier = VarProgram }) ]
  in
  let expr : syntax_expr = TernaryOp (Id "x", ValI 1, ValI 2) in
  Ir_of_ast.Expr.convert_expr vars None expr |> print_error;
  [%expect {| ternary opeartor has guard of type Int |}]

(* Ternary op: the two branches must have the same type *)
let%expect_test _ =
  let vars : variables_environment = [] in
  let expr : syntax_expr = TernaryOp (ValB true, ValI 1, ValB false) in
  Ir_of_ast.Expr.convert_expr vars None expr |> print_error;
  [%expect {| Sub-expressions have different types (Int and Bool) |}]

(* marginals(...) equality *)
let%expect_test _ =
  let vars : variables_environment = [ ("mu", tau_varprob) ] in
  let expr : syntax_expr = MarginalEq (Uniform 4, [ 0 ], Uniform 4) in
  (match Ir_of_ast.Expr.convert_expr vars None expr with
  | Ok { tau; _ } -> Stdlib.print_endline (show_basic_var_type tau)
  | Error e -> Stdlib.print_endline (Error.to_string_hum e));
  [%expect {| Bool |}]
