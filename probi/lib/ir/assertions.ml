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
  (* Expressions |E = v| that partitions a conditioning. We only store the
     E (v must be the conditioning variable) *)
  exprs : typed_expr list;
  p : assertion;
}

and assertion_tree =
  | Pure of typed_expr
  | Sure of typed_expr
  | Dist of typed_expr * distribution
  | Relational of typed_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Conditioning of decorated_conditioning
[@@deriving eq]

let assertion_of_assertion_tree (p : assertion_tree) : assertion = { p }
let is_dist (p : assertion) = match p.p with Dist _ -> true | _ -> false
