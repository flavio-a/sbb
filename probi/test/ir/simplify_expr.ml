open Ir.Expr
open Ir.Types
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

let x1 = mk_id "x1" TInteger
let x2 = mk_id "x2" TInteger
let x3 = mk_id "x3" TInteger

let pair (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Comma, a, b); tau = TPair (a.tau, b.tau) }

let print_expr (e : typed_expr) = show_expr e.expr |> Stdlib.print_endline

(* fst/snd of a literal pair should beta-reduce, not stay as fst(x1, x2) *)
let%expect_test "fst of literal pair reduces" =
  { expr = Unop (First, pair x1 x2); tau = x1.tau }
  |> simplify_expr |> print_expr;
  [%expect {| x1 |}]

let%expect_test "snd of literal pair reduces" =
  { expr = Unop (Second, pair x1 x2); tau = x2.tau }
  |> simplify_expr |> print_expr;
  [%expect {| x2 |}]

(* fst/snd of a non-literal pair-typed expression is left alone *)
let%expect_test "fst of non-literal pair is unchanged" =
  let p = mk_id "p" (TPair (TInteger, TInteger)) in
  { expr = Unop (First, p); tau = TInteger } |> simplify_expr |> print_expr;
  [%expect {| fst(p) |}]

(* (fst p, snd p) simplifies to p *)
let%expect_test "pair of fst, snd is simplified" =
  let p = mk_id "p" (TPair (TInteger, TInteger)) in
  let fstp = { expr = Unop (First, p); tau = TInteger } in
  let sndp = { expr = Unop (Second, p); tau = TInteger } in
  { expr = Binop (Comma, fstp, sndp); tau = p.tau }
  |> simplify_expr |> print_expr;
  [%expect {| p |}]

let v1 = mk_id "v1" TInteger
let v2 = mk_id "v2" TInteger
let v3 = mk_id "v3" TInteger

(* Equality between literal pairs splits into a conjunction of component
   equalities. *)
let%expect_test "equality of literal pairs splits" =
  { expr = Binop (Equal, pair x1 x2, pair v1 v2); tau = TBoolean }
  |> simplify_expr |> print_expr;
  [%expect {| v1 = x1 ∧ v2 = x2 |}]

(* Nested pairs (ie. tuples) fully flatten in one pass. *)
let%expect_test "equality of nested literal pairs fully flattens" =
  {
    expr = Binop (Equal, pair x1 (pair x2 x3), pair v1 (pair v2 v3));
    tau = TBoolean;
  }
  |> simplify_expr |> print_expr;
  [%expect {| v1 = x1 ∧ v2 = x2 ∧ v3 = x3 |}]

(* Disequality splits into a disjunction, by De Morgan. *)
let%expect_test "disequality of literal pairs splits" =
  { expr = Binop (NotEqual, pair x1 x2, pair v1 v2); tau = TBoolean }
  |> simplify_expr |> print_expr;
  [%expect {| x1 ≠ v1 ∨ x2 ≠ v2 |}]

(* Equality between opaque (non-literal) pair-typed expressions splits via
   fst/snd projections.

   TODO: this may prevent rewritings of p in q. For now let's keep it like this,
   but worth flagging for future attention. *)
let%expect_test "equality of non-literal pairs splits via projections" =
  let p = mk_id "p" (TPair (TInteger, TInteger)) in
  let q = mk_id "q" (TPair (TInteger, TInteger)) in
  { expr = Binop (Equal, p, q); tau = TBoolean } |> simplify_expr |> print_expr;
  [%expect {| fst(p) = fst(q) ∧ snd(p) = snd(q) |}]

(* Equality between one opaque and one literal pair, splits via
   projections and reorder. *)
let%expect_test "equality literal/non-literal via projections" =
  let p = mk_id "p" (TPair (TInteger, TInteger)) in
  { expr = Binop (Equal, p, pair x1 x2); tau = TBoolean }
  |> simplify_expr |> print_expr;
  [%expect {| x1 = fst(p) ∧ x2 = snd(p) |}]
