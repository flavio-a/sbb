(* Utils to inline definitions of distributions *)

open Ast.Syntax

type state = Ast.Types.distribution_definitions

let rec replace_distr (defs : state) (mu : distribution) : state * distribution
    =
  match mu with
  | Id x -> (
      match List.assoc_opt x defs with
      | Some newx ->
          let newdefs, newx = replace_distr (List.remove_assoc x defs) newx in
          ((x, newx) :: newdefs, newx)
      | None -> (defs, mu))
  | _ -> (defs, mu)

(** Resolve every definition [x := mu_x] so that no [mu_x] is itself an [Id]
    bound in [defs]. Idempotent: each [x] is removed and re-added exactly once
    by [replace_distr], so the result has the same length as [defs]. *)
let simplify_defs (defs : state) : state =
  List.fold_left
    (fun acc (x, _) ->
      let newdefs, _ = replace_distr acc (Id x) in
      newdefs)
    defs defs

let traverse_with_state (constr : assertion list -> 'a)
    (f : state -> assertion -> state * assertion) (defs : state)
    (ps : assertion list) : state * 'a =
  let newdefs, newps = List.fold_left_map f defs ps in
  (newdefs, constr newps)

(** Inline distributions definitions, assumes defs has already been simplified
*)
let rec inline_distribution_definitions
    (defs : Ast.Types.distribution_definitions) (p : assertion) : assertion =
  let inline_rec = inline_distribution_definitions defs in
  match p with
  | Id _ -> p
  | Pure _ -> p
  | And ps -> And (List.map inline_rec ps)
  | Star ps -> Star (List.map inline_rec ps)
  | Exist (x, t, p) -> Exist (x, t, inline_rec p)
  | Dist (ai, mu) ->
      let _, newmu = replace_distr defs mu in
      Dist (ai, newmu)
  | Sure _ -> p
  | Conditioning (mu, x, p) ->
      let _, newmu = replace_distr defs mu in
      Conditioning (newmu, x, inline_rec p)
  | Relational _ -> p
  | Own _ -> p
