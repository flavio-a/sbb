open Ir.Types
open Ir.Expr
open Ir.Distribution
open Base

let mk_id (id : string) (tau : basic_var_type) : typed_expr =
  {
    expr =
      Id
        {
          id;
          idx = None;
          tau = { var_type = TBasic tau; qualifier = VarProgram };
        };
    tau;
  }

let mk_dist_evar (id : string) (tau : basic_var_type) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau; qualifier = VarExistential };
    }

let pair (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Comma, a, b); tau = TPair (a.tau, b.tau) }

(* ========================================================================== *)
(* are_expr_equal *)

let print_bool (b : bool) = Bool.to_string b |> Stdlib.print_endline

let%expect_test "eta-expansion: (fst q, snd q) is recognized equal to q" =
  let q = mk_id "q" (TPair (TBoolean, TIntegerBounded 10)) in
  let fst_q = { expr = Unop (First, q); tau = TBoolean } in
  let snd_q = { expr = Unop (Second, q); tau = TIntegerBounded 10 } in
  are_expr_equal (pair fst_q snd_q) q |> print_bool;
  [%expect {| true |}]

let%expect_test "unrelated opaque pairs are not equal" =
  let p = mk_id "p" (TPair (TBoolean, TBoolean)) in
  let q = mk_id "q" (TPair (TBoolean, TBoolean)) in
  are_expr_equal p q |> print_bool;
  [%expect {| false |}]
