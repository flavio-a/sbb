(** Tests conversion of AST expressions to IR *)

open Ast.Syntax
open Ir.Types
open Ir.Expr
open Ir.Environemnt
open Base

let compare_expected (expected : Ir.Expr.typed_expr)
    (v : Ir.Expr.typed_expr Or_error.t) : unit =
  match v with
  | Ok v ->
      (if equal_typed_expr expected v then "ok"
       else "mismatch: got " ^ show_typed_expr v)
      |> Stdlib.print_endline
  | Error e -> Stdlib.print_endline (Error.to_string_hum e)

let tau_varprob_env =
  {
    var_type = TBasic TReal;
    qualifier = EnvVarUniversal { tau = TBoolean; expr = ValB true };
  }

let tau_varprob = env_to_var_type tau_varprob_env

let%expect_test _ =
  let vars : variables_environment = [ ("p", tau_varprob_env) ] in
  let expr : bexpr = Comparison (NotEqual, ValR 0.0, Id "p") in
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
  Ir_of_ast.Expr.convert_bexpr vars None expr |> compare_expected expected;
  [%expect {| ok |}]

(* Pairs and comma *)
let%expect_test _ =
  let tau_pair : basic_var_type = TPair (TBoolean, TInteger) in
  let tau_q = { var_type = TBasic tau_pair; qualifier = EnvVarProgram } in
  let vars : variables_environment = [ ("q", tau_q) ] in
  let expr : bexpr =
    Comparison (Equal, Binop (Comma, ValB true, ValI 42), Id "q")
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
            {
              tau = tau_pair;
              expr = Id { id = "q"; tau = env_to_var_type tau_q; idx = None };
            } );
    }
  in
  Ir_of_ast.Expr.convert_bexpr vars None expr |> compare_expected expected;
  [%expect {| ok |}]
