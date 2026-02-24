(** Type for probability spaces of precise assertions *)

open Ir.Types
open Ir.Program_states
open Ir.Expr
open Ir.Distribution
open Base

type precise_assertion_leaf =
  | PrecisePure of typed_expr
  | PreciseSure of typed_expr
  | PreciseDist of typed_expr * distribution
[@@deriving eq]

type precise_assertion = {
  conds : (distribution * identifier) list;
  ps : precise_assertion_leaf list;
}
[@@deriving eq]
(** Internal representation of precise assertions. conds is a list of
    conditionings, and ps is a list of *-conjunct leaves.

    We observe that we can always reduce precise assertions to a normal form:
    thanks to C-FRAME and C-PRECISE-UNFRAME we can (equivalently) push * inside
    C. Therefore, we have a sequence of conditionings at the top, followed by a
    single *-conjunct of all the leaves.

    Note that conditionings are sorted: they should be resolved from head to
    tail (an inner conditioning can depend on an outer one). *)

(** We represent atoms as either the special value Null (the only atom of
    probability 0), an index or a compound of other atoms. *)
type atom =
  | AtNull
  | AtBase of int
  | AtPair of value * atom
  | AtList of atom list
[@@deriving show { with_path = false }, eq, ord, sexp]

(* An atoms_set describes how a valid atom looks like *)
type atoms_set =
  (* A valid atom for (FiniteS n) is (Base j) for 0 <= j < n *)
  | ASFinite of int
  | ASPair of finite_distribution_support * (value, atoms_set) List.Assoc.t
  | ASList of atoms_set list

type prob_measure = atom -> Z3.Expr.expr
(** A probability measure returns a Z3 expression of real sort, so that it can
    contain uninterpreted variables *)

type prob_space = {
  atoms : atoms_set;
  mk_state_in_atom :
    Smtencoding.Program_states.accessors_association -> atom -> Z3.Expr.expr;
      (** Given an expression (the state) and an atom for the current σ-algebra,
          returns a Z3 expression encoding that the state is in the atom *)
  mu : prob_measure;
  has_model_constraint :
    Smtencoding.Program_states.accessors_association -> Z3.Expr.expr;
}
(** A probability space is described by a set of atoms, a function encoding
    belonging of a state to an atom (these two defines the σ-algebra), a
    probability measure and an additional expression encoding the existence of a
    (valid) model for the formula. *)

let invalid_atom = Invalid_argument "Invalid atom shape"
