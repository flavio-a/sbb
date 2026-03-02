open Ir.Assertions
open Base

(** Given a sub assertion f and an assertion p, it removes f from the top level
    *-conjuction (either * or ∧) if it can find it. If p is not a *-conjunction,
    or if f is not one of the conjuncts, raises Invalid_argument. *)
let remove_from_top_level (f : assertion_tree) (p : assertion) : assertion =
  let ps = Option.value_exn (is_star p) in
  Star (List.filter ~f:(fun q -> equal_assertion_tree f q.p) ps) |> aoat

(** Given a predicate on assertions and two assertions p, q, checks if they are
    both star at the top level and find a *-conjunct that appears in both and
    satisfy the predicate. *)
let find_matching_star_conjunct (pred : assertion -> bool) (p : assertion)
    (q : assertion) : assertion list option =
  Option.bind (is_star p) ~f:(fun ps ->
      let (filtered_ps : assertion list) = List.filter ~f:pred ps in
      is_star q
      |> Option.map ~f:(fun qs ->
          filtered_ps |> List.filter ~f:(List.mem qs ~equal:equal_assertion)))
