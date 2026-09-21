open Ir.Types
open Solver.State_t
open Solver.Step_output_monad
open Solver.Solve_steps
open Base
module Show = Test_common.Show

let evar (name : string) : quantified_identifier =
  QIExistential (name, TDistribution TBoolean)

let print_splice (above_x : quantified_identifier list)
    (introduced : introduced_evar list) : unit =
  let above_x', spliced = splice_introduced above_x introduced in
  List.map above_x' ~f:to_identifier
  |> String.concat ~sep:" "
  |> Printf.sprintf "above_x: %s"
  |> Show.line;
  List.map spliced ~f:(fun { qi; anchor } -> to_identifier qi ^ "<" ^ anchor)
  |> String.concat ~sep:" "
  |> Printf.sprintf "spliced (newest first): %s"
  |> Show.line

(* ========================================================================== *)
(* splice_introduced *)

let%expect_test "a batch of halves lands before its anchor, in Λ order" =
  (* Recorded newest-first: the step inserted mu1 then mu2, both before mu. *)
  print_splice
    [ evar "a"; evar "mu" ]
    [ { qi = evar "mu2"; anchor = "mu" }; { qi = evar "mu1"; anchor = "mu" } ];
  [%expect
    {|
    above_x: a mu1 mu2 mu
    spliced (newest first): mu2<mu mu1<mu
    |}]

let%expect_test "an evar anchored to one introduced earlier finds it" =
  print_splice
    [ evar "mu" ]
    [ { qi = evar "mu11"; anchor = "mu1" }; { qi = evar "mu1"; anchor = "mu" } ];
  [%expect
    {|
    above_x: mu11 mu1 mu
    spliced (newest first): mu11<mu1 mu1<mu
    |}]

let%expect_test "an evar anchored outside above_x is left to its branch" =
  print_splice
    [ evar "mu" ]
    [ { qi = evar "nu1"; anchor = "nu" }; { qi = evar "mu1"; anchor = "mu" } ];
  [%expect {|
    above_x: mu1 mu
    spliced (newest first): mu1<mu
    |}]

(* ========================================================================== *)
(* make_step_q: the joint push-forward on a goal that is exactly one Dist *)

open Ir.Distribution
open Ir.Assertions
open Test_common.Build
open Solver_fixtures

let flip = BernoulliF 0.5
let dist e mu = Dist (e, mu) |> aoat
let a1 = var_e "a1" TBoolean
let b1 = var_e "b1" TBoolean
let r = var_e "r" TBoolean

(* trichina-gate-fail's blocked state *)
let p_trichina = Star [ dist a1 flip; dist b1 flip; dist r flip ] |> aoat
let mu_own = dist_var ~qualifier:VarExistential "mu_own" TBoolean

let goal_of (q : assertion) : goal =
  {
    prog_vars = [];
    lambda = [ QIExistential ("mu_own", TDistribution TBoolean) ];
    gamma = [];
    p = p_trichina;
    q;
  }

let print_step (state : goal) : unit =
  match make_step_q ~push_forward:false ctx state default_step_info with
  | Unsolvable reason -> show_failure_reason reason |> Show.line
  | Progress (state', info) ->
      Printf.sprintf "%s\nunifiers: [%s]"
        (Solver.Printer.string_of_goal state')
        (List.map info.unifiers ~f:string_of_unifier |> String.concat ~sep:", ")
      |> Show.line

let%expect_test "a single Dist goal over several owned variables is closed" =
  goal_of (dist (binop And a1 b1) mu_own) |> print_step;
  [%expect
    {|
    Lambda:
      ∃ mu_own : Distr(Bool)
    Gamma:

    P: a1 ~ Ber(0.50) * b1 ~ Ber(0.50) * r ~ Ber(0.50)
    Q: [true]
    unifiers: [mu_own := (#x_pf <- Ber(0.50) ⊗ Ber(0.50); fst(#x_pf) ∧ snd(#x_pf))]
    |}]

let%expect_test "not offered on a *-conjunct" =
  (* Each conjunct alone would be a joint push-forward, and no ordinary rule
     matches either (∧ is not invertible in either argument); together they
     would consume a1 ~ flip twice. Left to the alternatives-based wirings. *)
  Star [ dist (binop And a1 b1) mu_own; dist (binop And a1 r) mu_own ]
  |> aoat |> goal_of |> print_step;
  [%expect {| QNotStep |}]

let%expect_test "off under --push-forward off" =
  let saved = Local_config.get () in
  Local_config.init { saved with push_forward = PFOff };
  goal_of (dist (binop And a1 b1) mu_own) |> print_step;
  Local_config.init saved;
  [%expect {| QNotStep |}]
