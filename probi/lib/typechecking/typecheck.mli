(* Basic type-checking: makes sure all definitions are bound enough *)
open Assertions.Types
open Assertions.Syntax
open Utils.Result_monad

val distribution_output_type :
  variables_types ->
  distribution_definitions ->
  distribution ->
  (basic_var_type, string) result

val check_single_assertion_definitions :
  variables_types ->
  distribution_definitions ->
  assertion_definitions ->
  assertion ->
  ok_or_error
(** Check that one assertion is correctly defined given some variable typings,
    some distribution definitions and some other assertion definitions. *)

val check_distribution_definitions :
  variables_types -> distribution_definitions -> ok_or_error

val check_assertion_definitions :
  variables_types ->
  distribution_definitions ->
  assertion_definitions ->
  ok_or_error
(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *)
