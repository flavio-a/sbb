(** Mostly deconstructors *)

open Solver_assertions
module Syntax = Assertions.Syntax

let is_star (p : assertion) : assertion list option =
  match p.p with Star ps -> Some ps | _ -> None

let is_and (p : assertion) : assertion list option =
  match p.p with And ps -> Some ps | _ -> None

let is_dist (p : assertion) :
    (Syntax.indexed_aexpr * Syntax.distribution) option =
  match p.p with Dist (ai, mu) -> Some (ai, mu) | _ -> None

let is_sure (p : assertion) : (Syntax.bexpr * int) option =
  match p.p with Sure (b, i) -> Some (b, i) | _ -> None

let is_conditioning (p : assertion) :
    (Syntax.distribution * identifier * assertion) option =
  match p.p with Conditioning (mu, v, p') -> Some (mu, v, p') | _ -> None

(** Given a sub assertion f and an assertion p, it removes f from the top level
    *-conjuction (either * or ∧) if it can find it. If p is not a *-conjunction,
    or if f is not one of the conjuncts, raises Invalid_argument otherwise. *)
let remove_from_top_level (f : assertion_tree) (p : assertion) : assertion =
  let ps = Option.get (is_star p) in
  assertion_of_assertion_tree (Star (List.filter (fun q -> q.p == f) ps))

(** Given a predicate on assertions and two assertions p, q, checks if they are
    both star at the top level and find a *-conjunct that appears in both and
    satisfy the predicate. *)
let find_matching_star_conjunct (pred : assertion -> bool) (p : assertion)
    (q : assertion) : assertion option =
  let flip_mem : 'a list -> 'a -> bool = Fun.flip List.mem in
  let hd_opt (l : 'a list) : 'a option =
    match l with [] -> None | x :: _ -> Some x
  in
  Option.bind (is_star p) (fun ps ->
      Option.bind (is_star q) (fun qs ->
          List.filter pred ps |> List.filter (flip_mem qs) |> hd_opt))

(** Get a name fresh wrt to the given set of identifiers. *)
let fresh_name (varset : Properties.FV.var_set) : identifier =
  let rec get_new (n : int) : string =
    let fresh = "#" ^ string_of_int n in
    if Properties.FVS.mem fresh varset then get_new (n + 1) else fresh
  in
  get_new 0
