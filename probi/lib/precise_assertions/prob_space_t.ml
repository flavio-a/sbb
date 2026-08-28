(** Type for probability spaces of precise assertions *)

open Smtencoding.Encode_program_states
open Atoms

type prob_measure = atom -> Smtml.Expr.t
(** A probability measure returns an SMT expression of real sort, so that it can
    contain uninterpreted variables *)

type prob_space = {
  atoms : atoms_set;
  mk_state_in_atom : accessors_association -> atom -> Smtml.Expr.t;
      (** Given an expression (the state) and an atom for the current σ-algebra,
          returns an SMT expression encoding that the state is in the atom *)
  mu : prob_measure;
  has_model_constraint : accessors_association -> Smtml.Expr.t;
}
(** A probability space is described by a set of atoms, a function encoding
    belonging of a state to an atom (these two defines the σ-algebra), a
    probability measure and an additional expression encoding the existence of a
    (valid) model for the formula. *)
