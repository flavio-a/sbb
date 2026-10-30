(** Description of the internal representation of the solver's state *)

open Ir.Types
open Ir.Freevars
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Base

(** Quantified variables carry around both a quantifier and a constraint. They
    are ordered, since newer ones can depend on older ones *)
type quantified_identifier =
  | QIUniversal of identifier * var_type
      [@printer
        fun fmt (id, tau) -> fprintf fmt "∀ %s : %s" id (show_var_type tau)]
  | QIExistential of identifier * var_type
      [@printer
        fun fmt (id, tau) -> fprintf fmt "∃ %s : %s" id (show_var_type tau)]
  | QIConditioning of identifier * distribution
      [@printer
        fun fmt (id, eta) -> fprintf fmt "C %s <- %s" id (show_distribution eta)]
  | QISize of identifier [@printer fun fmt id -> fprintf fmt "∀ %s : size" id]
      (** A size variable: a universal Int [>= 1] that types refer to via
          [BVar]. The solver never renames, substitutes, instantiates or
          eliminates it, or types would refer to a stale name. *)
[@@deriving eq, show { with_path = false }]

let is_existential_qi (qi : quantified_identifier) : bool =
  match qi with QIExistential _ -> true | _ -> false

let to_identifier (qi : quantified_identifier) : identifier =
  match qi with
  | QIUniversal (id, _)
  | QIExistential (id, _)
  | QIConditioning (id, _)
  | QISize id ->
      id

let fv_qi (qi : quantified_identifier) : var_set =
  match qi with
  | QIUniversal (id, _) -> singleton id
  | QIExistential (id, _) -> singleton id
  | QISize id -> singleton id
  | QIConditioning (id, mu) -> add (fv_distribution mu) id

type goal = {
  prog_vars : var_type definitions;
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
  | PreciseNotEncodable
  | SMTFailure
  | SMTNotValid
  | RelationalNotImplemented
  | AndUnsolvable
  | QNotStep
  | InstantiationNotPossible
  | Debug of Error.t
[@@deriving eq, show { with_path = false }]
