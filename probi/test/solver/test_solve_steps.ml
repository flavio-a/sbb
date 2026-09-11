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
