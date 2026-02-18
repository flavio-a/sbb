(** Internal representation (IR) for assertions *)

open Types
open Expr
open Distribution
open Base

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
