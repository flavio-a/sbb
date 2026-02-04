(** Description of the internal representation of the solver's state *)

open Ir.Expr
open Ir.Assertions
open Base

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
  | UniversalD of identifier * distribution_support * quantified_goal
  | Existential of identifier * var_type * quantified_goal

type solver_state = context * quantified_goal list
type rule_output = quantified_goal list * bool

type rule = context -> single_goal -> quantified_goal list * bool
(** A rule operates on a single goal. First it checks for applicability (which
    may change the annotations in the state), and then if possible it fires. The
    additional boolean records whether the rule was fired or not. *)
