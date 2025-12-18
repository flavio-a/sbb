(** Type of probability spaces *)

(* An atom is just an index or a sequence (pair or list) of atoms *)
type atom = Base of int | Pair of atom * atom | List of atom list [@@deriving show { with_path = false }]

(* An atoms_set describes how a valid atom looks like *)
type atoms_set =
  (* A valid atom for (FiniteS n) is (Base j) for 0 <= j < n *)
  | FiniteS of int
  | PairS of atoms_set * atoms_set
  | ListS of atoms_set list

(* A σ-algebra is described by the set of atoms and a function from states to atoms *)
type sigma_alg = {
  atoms : atoms_set;
  add_state_constraints :
    Z3.context ->
    Z3.Solver.solver ->
    Smtencoding.Program_states.accessors_association ->
    Z3.Expr.expr ->
    atom ->
    unit;
      (** Given an expression (representing the state) and an atom for current
          σ-algebra, adds to the SMT solver constraints forcing the state to be
          in that atom *)
}

type prob_measure = atom -> float

(* A probability space is described by a σ-algebra and a function from atoms to
   probabilities *)
type prob_space = { salg : sigma_alg; mu : prob_measure }
type resource = prob_space option

let invalid_atom = Invalid_argument "Invalid atom at pure assertion"
