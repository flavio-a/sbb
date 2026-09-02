open Ir.Types
open Ir.Expr_gen
open Ir.Distribution
open Solver.Unifiers
open Base

(* Builders for Bind bodies. *)

let tau10 = TIntegerBounded 10

let bvar (x : string) : pure_expr =
  {
    expr =
      Id
        {
          id = x;
          idx = None;
          tau = { var_type = TBasic tau10; qualifier = VarBind };
        };
    tau = tau10;
  }

let int_lit (n : int) : pure_expr = { expr = ValI n; tau = TIntegerBounded n }

(* x % n *)
let modn (n : int) (x : string) : pure_expr =
  { expr = Binop (Mod, bvar x, int_lit n); tau = TIntegerBounded n }

let bind_exn (x : string) (mu : distribution) (e : pure_expr) : distribution =
  mk_bind x mu e |> Or_error.ok_exn

let mu_evar (id : string) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau10; qualifier = VarExistential };
    }

let mu_uvar (id : string) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau10; qualifier = VarUniversal };
    }

let print_result (r : unifier list option) : unit =
  (match r with
    | None -> "None"
    | Some us ->
        List.map us ~f:(fun u ->
            match u with
            | UEDistr (x, mu) ->
                Printf.sprintf "%s := %s" x.id (show_distribution mu)
            | UEBasicV (x, v) ->
                Printf.sprintf "%s := %s" x.id (Ir.Program_states.show_value v)
            | UEBasicI (x, y) -> Printf.sprintf "%s := %s" x.id y.id)
        |> String.concat ~sep:", " |> Printf.sprintf "Some [%s]")
  |> Stdlib.print_endline

(* ========================================================================== *)
(* unify_distrs on Bind.

   mu1 comes from P and carries no evars; mu2 is the goal's distribution. *)

let%expect_test "two binds with the same body and source unify trivially" =
  unify_distrs
    (bind_exn "x" (Uniform 10) (modn 2 "x"))
    (bind_exn "y" (Uniform 10) (modn 2 "y"))
  |> print_result;
  [%expect {| Some [] |}]

let%expect_test "an evar source is instantiated when the bodies agree" =
  (* This is the shape the push-forward rule will produce: the goal asks for
     `?nu` pushed along some function, P owns the same function pushed along a
     known distribution. *)
  unify_distrs
    (bind_exn "x" (Uniform 10) (modn 2 "x"))
    (bind_exn "y" (mu_evar "nu") (modn 2 "y"))
  |> print_result;
  [%expect {| Some [nu := U(10)] |}]

let%expect_test "different bodies do not unify" =
  unify_distrs
    (bind_exn "x" (Uniform 10) (modn 2 "x"))
    (bind_exn "y" (mu_evar "nu") (modn 3 "y"))
  |> print_result;
  [%expect {| None |}]

let%expect_test "same body but sources that cannot unify" =
  (* Two distinct universal distributions of the same output type, so the
     binders are annotated identically and the bodies really are α-equal: the
     None below comes from the sources, not from a body mismatch. *)
  unify_distrs
    (bind_exn "x" (mu_uvar "nu1") (modn 2 "x"))
    (bind_exn "y" (mu_uvar "nu2") (modn 2 "y"))
  |> print_result;
  [%expect {| None |}]

let%expect_test "a bind does not unify with the distribution it ranges over" =
  (* Even for an identity body this stays None: recognizing it belongs in a
     distribution simplifier, not in unification. *)
  unify_distrs (Uniform 10) (bind_exn "y" (Uniform 10) (bvar "y"))
  |> print_result;
  unify_distrs (bind_exn "x" (Uniform 10) (bvar "x")) (Uniform 10)
  |> print_result;
  [%expect {|
    None
    None
    |}]

let%expect_test "an unresolved evar in the goal takes the whole bind" =
  (* Not the Bind case: this goes through the existing Id branch, and is what
     the push-forward rule will rely on. *)
  unify_distrs (bind_exn "x" (Uniform 10) (modn 2 "x")) (mu_evar "nu")
  |> print_result;
  [%expect {| Some [nu := (x <- U(10); x % 2)] |}]
