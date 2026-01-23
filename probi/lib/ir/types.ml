(** OCaml types to store the type of stuff appearing in assertions *)

open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show]

type basic_var_type =
  | TBoolean [@printer fun fmt () -> fprintf fmt "Bool"]
  | TInteger [@printer fun fmt () -> fprintf fmt "Int"]
  | TReal [@printer fun fmt () -> fprintf fmt "Real"]
[@@deriving eq, show { with_path = false }]

type var_type =
  | TBasic of basic_var_type [@printer fun fmt t -> pp_basic_var_type fmt t]
  | TDistribution of basic_var_type
      [@printer
        fun fmt t ->
          fprintf fmt "Distr(";
          pp_basic_var_type fmt t;
          fprintf fmt ")"]
[@@deriving eq, show { with_path = false }]

type var_qualifier =
  | VarProgram
  | VarUniversal
  | VarExistential
  | VarConditioning
[@@deriving eq, show]

type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

type annotated_identifier = { id : identifier; tau : annotated_var_type }
[@@deriving eq, show]

type 'a definitions = (identifier, 'a) List.Assoc.t
type variables_types = annotated_var_type definitions
(*
type distribution_definitions = distribution definitions
type assertion_definitions = (identifier, assertion) List.Assoc.t
*)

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
