(** Description of the internal representation of the solver's state *)

open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Base

(** Quantified variables carry around both a quantifier and a constraint. They
    are ordered, since newer ones can depend on older ones *)
type quantified_identifier =
  | QIUniversal of identifier * var_type
  | QIExistential of identifier * var_type
  | QIConditioning of identifier * distribution
[@@deriving eq, show { with_path = false }]

let is_existential_qi (qi : quantified_identifier) : bool =
  match qi with QIExistential _ -> true | _ -> false

let to_identifier (qi : quantified_identifier) : identifier =
  match qi with
  | QIUniversal (id, _) | QIExistential (id, _) | QIConditioning (id, _) -> id

type goal = {
  lambda : quantified_identifier list;
  gamma : typed_expr list;
  p : assertion;
  q : assertion;
}
[@@deriving eq, show { with_path = false }]
(** A single goal Λ ▹ Γ; P ⊢ Q is interpreted as Γ * P ⊢ Q, where Γ is a list of
    pure and sure expressions, *-conjoined. Λ is a list of variables, with
    associated quantifier/constraints. *)

type failure_reason =
  | EVar
  | NotPrecise
  | SMTFailure
  | SMTNotValid
  | RelationalNotImplemented
  | AndUnsolvable
  | QNotStep
  | InstantiationNotPossible
  | Debug of Error.t
[@@deriving eq, show { with_path = false }]

type 'a step_output = Unsolvable of failure_reason | Solved | Progress of 'a
[@@deriving eq, show { with_path = false }]

let show_unit_step_output (o : unit step_output) : string =
  match o with
  | Solved | Progress () -> "Solved"
  | Unsolvable reason -> "Unsolvable: " ^ show_failure_reason reason
