(** Type of probability spaces *)

open Sexplib.Std

(* An atom is just an index or a sequence (pair or list) of atoms *)
type atom = Base of int | Pair of atom * atom | List of atom list
[@@deriving show { with_path = false }, eq, ord, sexp]

(* An atoms_set describes how a valid atom looks like *)
type atoms_set =
  (* A valid atom for (FiniteS n) is (Base j) for 0 <= j < n *)
  | FiniteS of int
  | PairS of atoms_set * atoms_set
  | ListS of atoms_set list
[@@deriving eq]

(* A σ-algebra is described by the set of atoms and a function from states to atoms *)
type sigma_alg = {
  atoms : atoms_set;
  make_state_in_atom :
    Z3.context ->
    Smtencoding.Program_states.accessors_association ->
    Z3.Expr.expr ->
    atom ->
    Z3.Expr.expr;
      (** Given an expression (the state) and an atom for the current σ-algebra,
          returns a Z3 expression encoding that the state is in the atom *)
}

type prob_measure = atom -> Z3.Expr.expr
(** A probability measure returns a Z3 expression of real sort, so that it can
    contain uninterpreted variables *)

(* A probability space is described by a σ-algebra and a function from atoms to
   probabilities *)
type prob_space = { salg : sigma_alg; mu : prob_measure }
type resource = prob_space option

let invalid_atom = Invalid_argument "Invalid atom at pure assertion"
