open Ir.Types
open Ir.Program_states
open Ir.Distribution
open Test_common.Build
module Show = Test_common.Show

(* ========================================================================== *)
(* Boolean supports.

   FSBoolean's first component says whether *false* is in the support. The
   degenerate Bernoullis are the only place that convention is observable --
   for p strictly between 0 and 1 both components are true either way -- so
   they are worth pinning. Getting them backwards puts the outcome of
   probability 0 in the support and leaves out the one of probability 1, which
   makes the atoms of the induced probability space carry no mass at all. *)

let%expect_test "Ber(0) is always false" =
  Show.support (BernoulliF 0.0);
  [%expect {| (BooleanV false) |}]

let%expect_test "Ber(1) is always true" =
  Show.support (BernoulliF 1.0);
  [%expect {| (BooleanV true) |}]

let%expect_test "Ber(0.5) can be either" =
  Show.support (BernoulliF 0.5);
  [%expect {| (BooleanV false), (BooleanV true) |}]

let%expect_test "a delta agrees with the same convention" =
  Show.support (DeltaV (BooleanV true));
  Show.support (DeltaV (BooleanV false));
  [%expect {|
    (BooleanV true)
    (BooleanV false)
    |}]

let%expect_test "and so does an unknown Bernoulli parameter" =
  Show.support (BernoulliI (ident ~qualifier:VarUniversal "p" TReal));
  [%expect {| (BooleanV false), (BooleanV true) |}]
