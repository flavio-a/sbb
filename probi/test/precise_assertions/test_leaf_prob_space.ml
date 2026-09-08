(** Tests for the probability space of a single precise leaf.

    An atom of a [PreciseDist] leaf is an index into [all_support], and three
    independent parts of [probspace_of_precise_leaf] read that index back: the
    state constraint ([make_state_in_atom_dist]), the measure ([mu_dist]) and
    the atom count ([size_support]). They agree trivially whenever the support
    holds every value of its type, which is why a disagreement between them
    stayed invisible for so long.

    A boolean support is the one that stops holding every value of its type as
    soon as one outcome is impossible: [FSBoolean (false, true)] has a single
    atom, and that atom is *true*, not false. The cases below are exactly the
    distributions that produce such a support, and each pins the state
    constraint next to the measure so that the two cannot drift apart again. *)

open Base
open Ir.Types
open Ir.Distribution
open Precise_assertions.Atoms
open Precise_assertions.Precise_assertion
open Precise_assertions.Prob_space_t
open Smtencoding.Encode_program_states
open Test_utils

(* The typed_expr for the program variable c, taken from a converted assertion
   so that its annotations are the ones the solver would really build. *)
let c_expr : Ir.Expr.typed_expr =
  match (make_precise_vars vars cflip).ps with
  | [ PreciseDist (e, _) ] -> e
  | _ -> failwith "cflip should convert to a single Dist leaf"

let print_leaf (mu : distribution) : unit =
  let accessors, prog_vars = make_vars_accessors ~prefix:"_u_st_" ctx vars in
  let pspace =
    Precise_assertions.Leaf_prob_space.probspace_of_precise_leaf ctx prog_vars
      (PreciseDist (c_expr, mu))
  in
  all_atoms_of pspace.atoms
  |> List.iter ~f:(fun at ->
      (* The measure is simplified (a Bind sums over the preimage, so it comes
         out as an unevaluated sum); the state constraint is not, so that the
         value each atom stands for stays visible. *)
      Printf.sprintf "%s: state %s, mu = %s" (show_atom at)
        (Z3.Expr.to_string (pspace.mk_state_in_atom accessors at))
        (Z3.Expr.to_string (Z3.Expr.simplify (pspace.mu at) None))
      |> Stdio.print_endline)

(* ========================================================================== *)
(* The non-degenerate case, where both outcomes are possible and the atom index
   coincides with the boolean it stands for. *)

let%expect_test "Ber(0.5) has one atom per outcome" =
  print_leaf (BernoulliF 0.5);
  [%expect
    {|
    (AtBase 0): state (= _u_st_c false), mu = (/ 1.0 2.0)
    (AtBase 1): state (= _u_st_c true), mu = (/ 1.0 2.0)
    |}]

(* ========================================================================== *)
(* Degenerate Bernoullis: a single atom, carrying all the mass, and the state
   constraint must name the outcome that mass belongs to. Ber(1) is the case
   that used to come out as "c = false with probability 1" -- a self-
   contradictory premise, from which the SMT fallback proves anything. *)

let%expect_test "Ber(1) is true with probability 1" =
  print_leaf (BernoulliF 1.0);
  [%expect {| (AtBase 0): state (= _u_st_c true), mu = 1.0 |}]

let%expect_test "Ber(0) is false with probability 1" =
  print_leaf (BernoulliF 0.0);
  [%expect {| (AtBase 0): state (= _u_st_c false), mu = 1.0 |}]

(* ========================================================================== *)
(* A push-forward whose body is constant over the support of the distribution
   it binds is the third way to get here: x < 100 holds for every x in U(10),
   so the image is {true} even though the body's type is Bool. *)

let bind_body_lt (n : int) : Ir.Expr_gen.pure_expr =
  let x : Ir.Expr_gen.pure_expr =
    {
      expr =
        Id
          {
            id = "x";
            idx = None;
            tau =
              { var_type = TBasic (TIntegerBounded 10); qualifier = VarBind };
          };
      tau = TIntegerBounded 10;
    }
  in
  {
    expr = Binop (LessThan, x, { expr = ValI n; tau = TIntegerBounded (n + 1) });
    tau = TBoolean;
  }

let%expect_test "a Bind whose image is {true}" =
  print_leaf (mk_bind "x" (Uniform 10) (bind_body_lt 100) |> Or_error.ok_exn);
  [%expect {| (AtBase 0): state (= _u_st_c true), mu = 1.0 |}]

let%expect_test "a Bind whose image is {false}" =
  print_leaf (mk_bind "x" (Uniform 10) (bind_body_lt 0) |> Or_error.ok_exn);
  [%expect {| (AtBase 0): state (= _u_st_c false), mu = 1.0 |}]

let%expect_test "a Bind whose image is both booleans" =
  print_leaf (mk_bind "x" (Uniform 10) (bind_body_lt 5) |> Or_error.ok_exn);
  [%expect
    {|
    (AtBase 0): state (= _u_st_c false), mu = (/ 1.0 2.0)
    (AtBase 1): state (= _u_st_c true), mu = (/ 1.0 2.0)
    |}]

(* A boolean delta is a fourth producer of a one-atom boolean support
   ([support_of_delta] gives [DeltaV (BooleanV true)] the support
   [FSBoolean (false, true)]), but it cannot be pinned here: nothing in
   [Encode_distributions.probability_of_outcome] handles [DeltaV]/[DeltaI], so
   building the leaf raises before the indexing is ever exercised. If that gap
   is ever closed, add the two delta cases alongside the Bernoullis above. *)
