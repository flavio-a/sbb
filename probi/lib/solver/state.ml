(** Description of the internal representation of the solver's state *)

open Solver_assertions_t
open Assertions.Types

type context = variables_types * (identifier * assertion) list
(** A context is a type assignment and a map from identifiers to assertions *)

type single_goal = { gamma : assertion list; p : assertion; q : assertion }
(** A single goal Γ; P ⊢ Q is interpreted as Γ * P ⊢ Q, where Γ is a list of
    persistent assertions interpreted in *-conjunction *)

(** The actual state consist of a list of quantified goals. Quantifications can
    alternate in any way *)
type quantified_goal =
  | Goal of single_goal
  | UniversalT of identifier * var_type * quantified_goal
  | UniversalD of
      identifier * Assertions.Types.distribution_support * quantified_goal
  | Existential of identifier * var_type * quantified_goal

type solver_state = context * quantified_goal list
