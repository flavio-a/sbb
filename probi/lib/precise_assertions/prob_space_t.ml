(** Type for probability spaces of precise assertions *)

open Ir.Program_states
open Ir.Expr
open Ir.Assertions
open Base

type precise_assertion_leaf =
  | PrecisePure of bexpr
  | PreciseDist of indexed_aexpr * distribution
  | PreciseSure of bexpr * int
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

(* A σ-algebra is described by the set of atoms and a function from states to atoms *)
type sigma_alg = {
  atoms : atoms_set;
  make_state_in_atom :
    Z3.context ->
    Smtencoding.Program_states.accessors_association ->
    atom ->
    Z3.Expr.expr;
      (** Given an expression (the state) and an atom for the current σ-algebra,
          returns a Z3 expression encoding that the state is in the atom *)
}

type prob_measure = atom -> Z3.Expr.expr
(** A probability measure returns a Z3 expression of real sort, so that it can
    contain uninterpreted variables *)

type leaf_prob_space = sigma_alg * prob_measure

(* A probability space is described by a σ-algebra, a function from atoms to
   probabilities and an additional expression encoding independence *)
type prob_space = {
  salg : sigma_alg;
  mu : prob_measure;
  independecy_constraint : Z3.Expr.expr;
}

let invalid_atom = Invalid_argument "Invalid atom shape"
