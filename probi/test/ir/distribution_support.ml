open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Base

let print_endline = Stdlib.print_endline

let print_support (mu : distribution) : unit =
  match support_of_finite_distribution mu with
  | Error e -> print_endline ("Error: " ^ Error.to_string_hum e)
  | Ok supp ->
      all_support supp |> List.map ~f:show_value |> String.concat ~sep:", "
      |> print_endline

(* ========================================================================== *)
(* Boolean supports.

   FSBoolean's first component says whether *false* is in the support. The
   degenerate Bernoullis are the only place that convention is observable --
   for p strictly between 0 and 1 both components are true either way -- so
   they are worth pinning. Getting them backwards puts the outcome of
   probability 0 in the support and leaves out the one of probability 1, which
   makes the atoms of the induced probability space carry no mass at all. *)

let%expect_test "Ber(0) is always false" =
  print_support (BernoulliF 0.0);
  [%expect {| (BooleanV false) |}]

let%expect_test "Ber(1) is always true" =
  print_support (BernoulliF 1.0);
  [%expect {| (BooleanV true) |}]

let%expect_test "Ber(0.5) can be either" =
  print_support (BernoulliF 0.5);
  [%expect {| (BooleanV false), (BooleanV true) |}]

let%expect_test "a delta agrees with the same convention" =
  print_support (DeltaV (BooleanV true));
  print_support (DeltaV (BooleanV false));
  [%expect {|
    (BooleanV true)
    (BooleanV false)
    |}]

let%expect_test "and so does an unknown Bernoulli parameter" =
  print_support
    (BernoulliI
       {
         id = "p";
         idx = None;
         tau = { var_type = TBasic TReal; qualifier = VarUniversal };
       });
  [%expect {| (BooleanV false), (BooleanV true) |}]
