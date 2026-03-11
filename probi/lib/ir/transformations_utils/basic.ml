(** Syntactic transformations of assertions that preserve the semantics *)

open Types
open Expr
open Assertions
open Base

let and_to_list (p : assertion) : assertion list =
  match p.p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p.p with Star ps -> ps | _ -> [ p ]

(** Simplifies *- and ∧-conjuncts: replace empty ones with [[true]], removes
    unary ones, flattens nested ones, removes [[true]] from conjuncts *)
let rec simplify_and_star (p : assertion) : assertion =
  if p.and_star_simplified then p
  else
    let aoat = aoat ~and_star_simplified:true in
    let pure_true = Pure { expr = ValB true; tau = TBoolean } |> aoat in
    match p.p with
    | Pure _ | Sure _ | Dist _ | Relational _ ->
        { p = p.p; and_star_simplified = true }
    | Exist (x, tau, p) -> Exist (x, tau, simplify_and_star p) |> aoat
    | Conditioning { eta; v; p; exprs } ->
        Conditioning { eta; v; exprs; p = simplify_and_star p } |> aoat
    | And [] | Star [] -> pure_true
    | And [ p ] | Star [ p ] -> simplify_and_star p
    | And ps -> (
        List.map ps ~f:simplify_and_star
        |> List.concat_map ~f:and_to_list
        |> List.filter ~f:(Fn.non (equal_assertion pure_true))
        |> fun ps ->
        match ps with [] -> pure_true | [ p ] -> p | _ -> And ps |> aoat)
    | Star ps -> (
        List.map ps ~f:simplify_and_star
        |> List.concat_map ~f:star_to_list
        |> List.filter ~f:(Fn.non (equal_assertion pure_true))
        |> fun ps ->
        match ps with [] -> pure_true | [ p ] -> p | _ -> Star ps |> aoat)

(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)
let rec bunched_assertions (p : assertion) : assertion list =
  match p.p with
  | And ps | Star ps -> List.concat_map ~f:bunched_assertions ps
  | Pure _ | Exist _ | Sure _ | Conditioning _ | Relational _ | Dist _ -> [ p ]

let is_sure_pure (p : assertion) : bool =
  match p.p with
  | Pure _ | Sure _ -> true
  | Dist _ | Relational _ | And _ | Star _ | Exist _ | Conditioning _ -> false

(* Helper for sure_no_and. *)
let rec sure_no_and_inner (p : assertion) : assertion =
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ -> p
  | Exist (x, tau, p) -> Exist (x, tau, sure_no_and_inner p) |> aoat
  | Conditioning { eta; v; p; exprs } ->
      Conditioning { eta; v; exprs; p = sure_no_and_inner p } |> aoat
  | Star _ | And _ ->
      let rest, sures = sure_no_and_helper p in
      Star (rest :: sures) |> aoat

(* Helper for sure_no_and. return p without any pure/sure in the top-level
   bunch, and the list of removed pures. It also applies sure_no_and
   recursively. *)
and sure_no_and_helper (p : assertion) : assertion * assertion list =
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ -> (p, [])
  | Exist (x, tau, p) -> (Exist (x, tau, sure_no_and_inner p) |> aoat, [])
  | Conditioning { eta; v; p; exprs } ->
      (Conditioning { eta; v; exprs; p = sure_no_and_inner p } |> aoat, [])
  | Star ps ->
      let sures_top, rest = List.partition_tf ps ~f:is_sure_pure in
      let rest', sures_inner =
        List.map rest ~f:sure_no_and_helper |> List.unzip
      in
      (Star rest' |> aoat, List.concat (sures_top :: sures_inner))
  | And ps ->
      let sures_top, rest = List.partition_tf ps ~f:is_sure_pure in
      let rest', sures_inner =
        List.map rest ~f:sure_no_and_helper |> List.unzip
      in
      (And rest' |> aoat, List.concat (sures_top :: sures_inner))

(** Uses [|.| ∧ P] <-> [|.| * P] to lift all sure (and pure) assertions in * at
    the top of a bunch. *)
let sure_no_and : assertion -> assertion =
  Fn.compose simplify_and_star sure_no_and_inner

(* Splits an expresison b in a list of exprs that are conjoined in b. *)
let rec split_sure (b : typed_expr) : typed_expr list =
  match b.expr with
  | Binop (And, b1, b2) -> List.concat_map ~f:split_sure [ b1; b2 ]
  | _ -> [ b ]
