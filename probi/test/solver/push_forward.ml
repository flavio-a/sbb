open Ir.Types
open Ir.Expr
open Ir.Distribution
open Solver.Match_push_forward
open Base

let ctx = Z3.mk_context []

let mk_id ?(qualifier = VarProgram) (id : string) (tau : basic_var_type) :
    typed_expr =
  {
    expr = Id { id; idx = None; tau = { var_type = TBasic tau; qualifier } };
    tau;
  }

let pair (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Comma, a, b); tau = TPair (a.tau, b.tau) }

let int_lit (n : int) : typed_expr = { expr = ValI n; tau = TInteger }

let binop op (a : typed_expr) (b : typed_expr) : typed_expr =
  {
    expr = Binop (op, a, b);
    tau = get_binop_result_type op a.tau b.tau |> Or_error.ok_exn;
  }

let mu_uvar (id : string) (tau : basic_var_type) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau; qualifier = VarUniversal };
    }

(* The binder gets its name from the global fresh-name counter, so printing it
   verbatim would pin these expectations to how many names the rest of the test
   library happened to draw first. Erase the "@n" suffix. *)
let erase_counter (s : string) : string =
  String.split_on_chars s ~on:[ '@' ]
  |> List.mapi ~f:(fun i chunk ->
      if i = 0 then chunk else String.lstrip ~drop:Char.is_digit chunk)
  |> String.concat

let print_result (mu : distribution option) : unit =
  Option.value_map mu ~default:"None" ~f:show_distribution
  |> erase_counter |> Stdlib.print_endline

(* ========================================================================== *)
(* push_forward *)

let tau101 = TIntegerBounded 101
let x1 = mk_id "x1" tau101
let x2 = mk_id "x2" tau101
let x3 = mk_id "x3" tau101

(* multiparty-sum-bluebell-conditioning-match: P owns ((x1, x2), x3) ~ mu123
   and Q wants (x1, (x2 + x3) % 101) ~ ?mu. The function is a projection of
   the first component together with a fold of the other two -- not injective,
   which is fine for a plain `e ~ mu` leaf. *)
let%expect_test
    "multiparty: (x1, (x2 + x3) % 101) as a function of (x1, x2, x3)" =
  let e1 = pair (pair x1 x2) x3 in
  let mu123 = mu_uvar "mu123" e1.tau in
  let target = pair x1 (binop Mod (binop Plus x2 x3) (int_lit 101)) in
  push_forward ~require_injective:false ctx e1 mu123 target |> print_result;
  [%expect
    {| (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101) |}]

(* von-neumann-extractor-obiwan: P owns len (through a conditioning over mu)
   and Q wants len + 1. Injective, as the conditioning case requires. *)
let%expect_test "obiwan: len + 1 as a function of len" =
  let len = mk_id "len" TInteger in
  let mu = mu_uvar "mu" TInteger in
  let target = binop Plus len (int_lit 1) in
  push_forward ~require_injective:true ctx len mu target |> print_result;
  [%expect {| (#x_pf <- mu; #x_pf + 1) |}]

let%expect_test "a projection of an owned pair is a push-forward too" =
  (* Sound, and the reason wiring this in can match a lot: the whole pair is
     consumed to justify one of its components. *)
  let e1 = pair x1 x2 in
  let mu12 = mu_uvar "mu12" e1.tau in
  push_forward ~require_injective:false ctx e1 mu12 x2 |> print_result;
  [%expect {| (#x_pf <- mu12; snd(#x_pf)) |}]

(* ========================================================================== *)
(* Cases that must not match *)

let%expect_test "a target not mentioning e1 does not match" =
  let y = mk_id "y" tau101 in
  let mu1 = mu_uvar "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 y |> print_result;
  [%expect {| None |}]

let%expect_test "the identity is left to plain equality" =
  let mu1 = mu_uvar "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 x1 |> print_result;
  [%expect {| None |}]

let%expect_test "a body still mentioning a program variable is refused" =
  (* x1 + y is not a function of x1 alone: y is randomness the premise says
     nothing about. mk_bind is what catches it. *)
  let y = mk_id "y" tau101 in
  let mu1 = mu_uvar "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 (binop Plus x1 y)
  |> print_result;
  [%expect {| None |}]

let%expect_test "a quantified variable in the body is fine" =
  (* Unlike a program variable: a universal is deterministic, so x1 + k really
     is a function of x1. *)
  let k = mk_id ~qualifier:VarUniversal "k" tau101 in
  let mu1 = mu_uvar "mu1" tau101 in
  push_forward ~require_injective:false ctx x1 mu1 (binop Plus x1 k)
  |> print_result;
  [%expect {| (#x_pf <- mu1; #x_pf + k) |}]

let%expect_test "require_injective rejects a non-injective function" =
  (* (x1 + x2) % 101 collapses 101 pairs onto each outcome, so it may not be
     pushed through a conditioning. Same call with the flag off succeeds. *)
  let e1 = pair x1 x2 in
  let mu12 = mu_uvar "mu12" e1.tau in
  let target = binop Mod (binop Plus x1 x2) (int_lit 101) in
  push_forward ~require_injective:true ctx e1 mu12 target |> print_result;
  push_forward ~require_injective:false ctx e1 mu12 target |> print_result;
  [%expect
    {|
    None
    (#x_pf <- mu12; fst(#x_pf) + snd(#x_pf) % 101)
    |}]
