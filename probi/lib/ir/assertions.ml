(** Internal representation (IR) for assertions *)

open Expr
open Base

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

(* Expressions |E<i> = v| that partitions a conditioning. We only store the E<i>
   (v must be the conditioning variable) *)
type partition_expression = indexed_aexpr [@@deriving eq]

type assertion = { p : assertion_tree }
(** Decorated assertions *)

and decorated_conditioning = {
  eta : distribution;
  v : identifier;
  p : assertion;
  exprs : partition_expression list;
}

and assertion_tree =
  | Id of identifier
  | Pure of bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Dist of indexed_aexpr * distribution
  | Sure of bexpr * int
  | Conditioning of decorated_conditioning
  | Relational of indexed_bexpr
[@@deriving eq]
