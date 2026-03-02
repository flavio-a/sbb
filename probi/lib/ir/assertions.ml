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
[@@deriving eq, show { with_path = false }]

let pp_assertion (fmt : Formatter.t) (p : assertion) : unit =
  pp_assertion_tree fmt p.p

let show_assertion (p : assertion) : string = show_assertion_tree p.p
let assertion_of_assertion_tree (p : assertion_tree) : assertion = { p }
let aoat = assertion_of_assertion_tree

(* Deconstructors *)
let is_star (p : assertion) : assertion list option =
  match p.p with Star ps -> Some ps | _ -> None

let is_and (p : assertion) : assertion list option =
  match p.p with And ps -> Some ps | _ -> None

let is_dist (p : assertion) : (typed_expr * distribution) option =
  match p.p with Dist (ai, mu) -> Some (ai, mu) | _ -> None

let is_sure (p : assertion) : typed_expr option =
  match p.p with Sure b -> Some b | _ -> None

let is_sure_pure (p : assertion) : typed_expr option =
  match p.p with Sure b | Pure b -> Some b | _ -> None

let is_conditioning (p : assertion) : decorated_conditioning option =
  match p.p with Conditioning c -> Some c | _ -> None

let is_existential (p : assertion) : (identifier * var_type * assertion) option
    =
  match p.p with Exist (x, tau, p') -> Some (x, tau, p') | _ -> None
