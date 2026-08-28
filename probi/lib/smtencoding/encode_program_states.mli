(** Encoding of (program) state in the SMT-solver. *)

open Ir.Types
open Ir.Program_states
open Base

type encoded_value =
  | Scalar of Smtml.Expr.t
  | Pair of encoded_value * encoded_value
      (** A probi value encoded for the SMT solver. Mirrors [basic_var_type]'s
          shape: either a single SMT term, or a pair of two (recursively)
          encoded values. smtml has no compound/datatype sort usable against the
          Z3 backend, so a [TPair] can't be a single fused SMT term the way it
          was under [Z3.Datatype]. *)

type accessors_association = (identifier, encoded_value) Hashtbl.t
(** Variables accessors: it's an association from identifiers to encoded values
    that retrieve that variable's value. *)

val leaves : encoded_value -> Smtml.Expr.t list
(** Flattens an encoded value into the list of its underlying scalar SMT terms,
    in First-then-Second order. *)

val expect_scalar : encoded_value -> Smtml.Expr.t
(** Extracts the underlying SMT term of an encoded value known to be scalar.
    Raises on [Pair]: for use where a caller knows (from the IR-level type, e.g.
    a value known to be [TBoolean]/[TInteger]/[TReal], not [TPair]) that the
    encoded value can only ever be a [Scalar]. *)

val smt_ty_of_basic : basic_var_type -> Smtml.Ty.t
(** The scalar SMT sort for a basic type. Raises on [TPair], which has no single
    SMT sort. Deliberately not derived from [Smtml.Expr.ty] on an already-built
    term: for a [Relop] node, [Expr.ty] returns the *operand* type (eg.
    [Ty_real] for comparing two reals), not [Ty_bool] -- so it can't be used to
    recover "is this boolean-valued" for an expression that is itself the result
    of a comparison. The IR's own static type is the reliable source of truth.
*)

val equal_encoded : encoded_value -> encoded_value -> Smtml.Expr.t
(** Componentwise equality of two encoded values of the same shape. Raises if
    the two values have different shapes. *)

val ite_encoded :
  Smtml.Expr.t -> encoded_value -> encoded_value -> encoded_value
(** Componentwise if-then-else between two encoded values of the same shape.
    Raises if the two values have different shapes. *)

val mk_basic_const : basic_var_type -> string -> encoded_value
(** Builds a fresh encoded constant of the given type named [name]: for a
    [TPair], recursively suffixes leaf names ([name ^ ".0"], [name ^ ".1"], ...)
    so every scalar leaf gets a distinct SMT symbol name. *)

val mk_var_const : var_type -> string -> encoded_value option
(** Like {!mk_basic_const}, for a full [var_type]: [None] for [TDistribution _],
    matching the old [get_variable_sort]'s domain. *)

val encode_program_value : value -> encoded_value
(** Encodes a concrete IR value as an encoded value. *)

val make_vars_accessors :
  prefix:string ->
  variables_environment ->
  accessors_association * Smtml.Expr.t list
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
