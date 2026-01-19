(** OCaml types to store the type of stuff appearing in assertions *)

open Syntax
open Base

type basic_var_type = Syntax.basic_var_type
type var_type = Syntax.var_type

type var_qualifier =
  | VarProgram
  | VarUniversal
  | VarExistential
  | VarConditioning
  (* | VarConstant of Program_states.value *)
[@@deriving eq, show]

type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

type variables_types = (Syntax.identifier, annotated_var_type) List.Assoc.t
type distribution_definitions = (Syntax.identifier * Syntax.distribution) list
type assertion_definitions = (Syntax.identifier * Syntax.assertion) list

(** Explanation:
    - for Boolean, first is whether true is in the support, second is whether
      false is
    - for IntegerB, the list contains all integers in the support *)
type finite_distribution_support =
  | Boolean of (bool * bool)
  | IntegerF of int list
[@@deriving eq]

type infinite_distribution_support = IntegerI | RealI [@@deriving eq]

type distribution_support =
  | Finite of finite_distribution_support
  | Infinite of infinite_distribution_support
[@@deriving eq]
