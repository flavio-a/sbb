(** Internal representation (IR) for assertions *)

open Expr
open Types
open Base

(** Explanation:
    - for Boolean, first is whether true is in the support, second is whether
      false is
    - for IntegerB, the list contains all integers in the support *)
type finite_distribution_support =
  | FSBoolean of (bool * bool)
  | FSInteger of int list
  | FSPair of finite_distribution_support * finite_distribution_support
[@@deriving eq]

type infinite_distribution_support = IntegerI | RealI [@@deriving eq]

type distribution_support =
  | Finite of finite_distribution_support
  | Infinite of infinite_distribution_support
[@@deriving eq]

type assertion = { p : assertion_tree }
(** Decorated assertions *)

and decorated_conditioning = {
  eta : distribution;
  v : identifier;
  p : assertion;
  (* Expressions |E = v| that partitions a conditioning. We only store the
     E (v must be the conditioning variable) *)
  exprs : typed_expr list;
}

and assertion_tree =
  | Pure of typed_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Dist of typed_expr * distribution
  | Sure of typed_expr
  | Conditioning of decorated_conditioning
  | Relational of typed_expr
[@@deriving eq]
