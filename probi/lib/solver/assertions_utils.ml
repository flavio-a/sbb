(** Mostly deconstructors *)

open Solver_assertions
module Syntax = Assertions.Syntax
open Assertions.Rename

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
  assertion_of_assertion_tree (Star (List.filter (fun q -> q.p = f) ps))

(** Given a predicate on assertions and two assertions p, q, checks if they are
    both star at the top level and find a *-conjunct that appears in both and
    satisfy the predicate. *)
let find_matching_star_conjunct (pred : assertion -> bool) (p : assertion)
    (q : assertion) : assertion list option =
  let flip_mem = Fun.flip List.mem in
  Option.bind (is_star p) (fun ps ->
      is_star q
      |> Option.map (fun qs -> List.filter pred ps |> List.filter (flip_mem qs)))

(** Get a name fresh wrt to the given set of identifiers. *)
let fresh_name (varset : Properties.FV.var_set) : identifier =
  let rec get_new (n : int) : string =
    let fresh = "#" ^ string_of_int n in
    if Properties.FVS.mem fresh varset then get_new (n + 1) else fresh
  in
  get_new 0

(** Renaming of variables

    Caveats: (1) assertion names are never renamed (even if they match), only
    "regular" variables are (2) renaming doesn't go through named assertions,
    all names in separately defined assertions are free. For instance, renaming
    x to y in `(x ~ mu) * p` where `p := |(x = 0)<1>|` doesn't rename the x in
    p. *)
let rec rename_variable (oldx : identifier) (newx : identifier) (p : assertion)
    : assertion =
  let r = rename_variable oldx newx in
  assertion_of_assertion_tree
    (match p.p with
    | Id _ -> p.p
    | Pure b -> Pure (rename_var_bexpr oldx newx b)
    | And ps -> And (List.map r ps)
    | Star ps -> Star (List.map r ps)
    | Exist (x, tau, p) -> Exist (x, tau, if x = oldx then p else r p)
    | Dist (ia, mu) ->
        Dist
          ( rename_var_indexed_aexpr oldx newx ia,
            rename_var_distribution oldx newx mu )
    | Sure (b, i) -> Sure (rename_var_bexpr oldx newx b, i)
    | Conditioning (mu, v, p) ->
        Conditioning (mu, v, if v = oldx then p else r p)
    | Relational ib -> Relational (rename_var_indexed_bexpr oldx newx ib))
