open Ir.Types
open Ir.Expr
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

let int_lit (n : int) : typed_expr = { expr = ValI n; tau = TInteger }

let pair (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Comma, a, b); tau = TPair (a.tau, b.tau) }

let plus (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Plus, a, b); tau = TInteger }

let fst_of (a : typed_expr) : typed_expr =
  { expr = Unop (First, a); tau = first_type a.tau |> Option.value_exn }

let snd_of (a : typed_expr) : typed_expr =
  { expr = Unop (Second, a); tau = second_type a.tau |> Option.value_exn }

let print_result ((e, found) : typed_expr * bool) : unit =
  Printf.sprintf "%s (replaced: %b)" (show_expr e.expr) found
  |> Stdlib.print_endline

(* The variable a push-forward body would be written in. *)
let v (tau : basic_var_type) : typed_expr =
  {
    expr =
      Id
        {
          id = "v";
          idx = None;
          tau = { var_type = TBasic tau; qualifier = VarBind };
        };
    tau;
  }

(* ========================================================================== *)
(* replace_subexpressions *)

let%expect_test "the projection map of a pair rewrites each leaf" =
  (* This is the shape the push-forward match builds: ((x1, x2), x3) is owned,
     so each of its leaves is known as a projection of the bound variable. *)
  let x1 = mk_id "x1" TInteger in
  let x2 = mk_id "x2" TInteger in
  let x3 = mk_id "x3" TInteger in
  let e1 = pair (pair x1 x2) x3 in
  let v = v e1.tau in
  let rewrites =
    [
      (e1, v);
      (pair x1 x2, fst_of v);
      (x1, fst_of (fst_of v));
      (x2, snd_of (fst_of v));
      (x3, snd_of v);
    ]
  in
  replace_subexpressions rewrites (pair x1 (plus x2 x3)) |> print_result;
  [%expect {| fst(fst(v)) , snd(fst(v)) + snd(v) (replaced: true) |}]

let%expect_test "the largest match wins, and its subterms are not revisited" =
  (* (x1, x2) matches whole, so the x1 and x2 rewrites must not also fire
     inside it. *)
  let x1 = mk_id "x1" TInteger in
  let x2 = mk_id "x2" TInteger in
  let v = v (TPair (TInteger, TInteger)) in
  let rewrites = [ (pair x1 x2, v); (x1, int_lit 0); (x2, int_lit 1) ] in
  replace_subexpressions rewrites (pair x1 x2) |> print_result;
  [%expect {| v (replaced: true) |}]

let%expect_test "leaves outside the largest match are still rewritten" =
  let x1 = mk_id "x1" TInteger in
  let x2 = mk_id "x2" TInteger in
  let v = v (TPair (TInteger, TInteger)) in
  let rewrites = [ (pair x1 x2, v); (x1, int_lit 0) ] in
  replace_subexpressions rewrites (plus (fst_of (pair x1 x2)) x1)
  |> print_result;
  [%expect {| fst(v) + 0 (replaced: true) |}]

let%expect_test "nothing to replace" =
  let x1 = mk_id "x1" TInteger in
  let y = mk_id "y" TInteger in
  replace_subexpressions [ (x1, int_lit 0) ] (plus y (int_lit 3))
  |> print_result;
  [%expect {| y + 3 (replaced: false) |}]

let%expect_test "an empty rewrite list is the identity" =
  let y = mk_id "y" TInteger in
  replace_subexpressions [] (plus y (int_lit 3)) |> print_result;
  [%expect {| y + 3 (replaced: false) |}]
