(** Type for probability spaces of precise assertions *)

open Smtencoding.Encode_program_states
open Atoms

type prob_measure = atom -> Z3.Expr.expr
(** A probability measure returns a Z3 expression of real sort, so that it can
    contain uninterpreted variables *)

type prob_space = {
  atoms : atoms_set;
  mk_state_in_atom : accessors_association -> atom -> Z3.Expr.expr;
      (** Given an expression (the state) and an atom for the current σ-algebra,
          returns a Z3 expression encoding that the state is in the atom *)
  mu : prob_measure;
  has_model_constraint : accessors_association -> Z3.Expr.expr;
}
(** A probability space is described by a set of atoms, a function encoding
    belonging of a state to an atom (these two defines the σ-algebra), a
    probability measure and an additional expression encoding the existence of a
    (valid) model for the formula. *)
