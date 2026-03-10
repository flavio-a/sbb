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

type solver_state = goal list

type failure_reason =
  | EVar
  | NotPrecise
  | SMTFailure
  | RelationalNotImplemented
  | AndUnsolvable
  | Debug of Error.t
[@@deriving eq, show { with_path = false }]

type 'a or_failure = ('a, failure_reason) Result.t

let of_or_error (v : 'a Or_error.t) : 'a or_failure =
  Result.map_error ~f:(Fn.const NotPrecise) v
