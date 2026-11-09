(** Encoding of (program) state in the SMT-solver. *)

open Ir.Types
open Ir.Program_states
open Base

type encoded_value =
  | Scalar of Z3.Expr.expr
  | Pair of encoded_value * encoded_value
      (** A probi value encoded for the SMT solver. Mirrors [basic_var_type]'s
          shape: either a single SMT term, or a pair of two (recursively)
          encoded values. Z3's OCaml bindings have no polymorphic/generic
          datatype sort, so a [TPair] isn't a single fused SMT term - it's an
          OCaml-level tree instead. *)

type accessors_association = (identifier, encoded_value) Hashtbl.t
(** Variables accessors: it's an association from identifiers to encoded values
    that retrieve that variable's value. *)

val leaves : encoded_value -> Z3.Expr.expr list
(** Flattens an encoded value into the list of its underlying scalar SMT terms,
    in First-then-Second order. *)

val equal_encoded : Z3.context -> encoded_value -> encoded_value -> Z3.Expr.expr
(** Componentwise equality of two encoded values of the same shape. Raises if
    the two values have different shapes. *)

val ite_encoded :
  Z3.context -> Z3.Expr.expr -> encoded_value -> encoded_value -> encoded_value
(** Componentwise if-then-else between two encoded values of the same shape.
    Raises if the two values have different shapes. *)

val as_scalar : encoded_value -> Z3.Expr.expr
(** Unwraps a [Scalar]. Raises on a [Pair]. *)

val mk_basic_sort : Z3.context -> basic_var_type -> Z3.Sort.sort
(** Sort of a scalar (non-pair) basic type. Raises on [TPair]. *)

val mk_basic_const : Z3.context -> basic_var_type -> string -> encoded_value
(** Builds a fresh encoded constant of the given type named [name]: for a
    [TPair], recursively suffixes leaf names ([name ^ ".0"], [name ^ ".1"], ...)
    so every scalar leaf gets a distinct SMT symbol name. *)

val scalar_leaves_of_identifier :
  annotated_identifier -> annotated_identifier list
(** Splits a pair-typed identifier into one scalar identifier per leaf, in
    First-then-Second order, each with the leaf's type and the same qualifier
    and index. A scalar (or distribution-typed) identifier is returned as is.

    The leaves are named as {!mk_basic_const} names the leaves of the pair, so
    the constant of a leaf ([Z3.Expr.mk_const_s] of its name and sort) is the
    very constant the encoding of [fst y] / [snd y] resolves to. *)

val mk_var_const : Z3.context -> var_type -> string -> encoded_value option
(** Like {!mk_basic_const}, for a full [var_type]: [None] for [TDistribution _],
    matching the old [get_variable_sort]'s domain. *)

val encode_program_value : Z3.context -> value -> encoded_value
(** Encodes a concrete IR value as an encoded value. *)

val make_vars_accessors :
  prefix:string ->
  Z3.context ->
  variables_environment ->
  accessors_association * Z3.Expr.expr list
(** Returns a list of accessors to variables: an association identifier ->
    encoded value, and the flat list of scalar SMT terms that make up the
    program state (used for existential/universal quantifier bindings). [prefix]
    is added to program variables. *)

val update_st_vars_accessors :
  variables_environment ->
  accessors_association ->
  accessors_association ->
  accessors_association
(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
