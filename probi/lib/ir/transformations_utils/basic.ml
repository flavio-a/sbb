(** Syntactic transformations of assertions that preserve the semantics *)

open Types
open Expr
open Assertions
open Freevars
open Rename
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

(* Goes through an assertion and "normalizes" equalities. Normalized equalities
   have identifiers on the left first, and if both LHS and RHS are identifiers
   they are sorted (lexicografically). *)
let rec normalize_equalities (b : typed_expr) : typed_expr =
  let wrap_in_b expr = { expr; tau = b.tau } in
  match b.expr with
  | Binop (Equal, b1, b2) ->
      (let b1 = normalize_equalities b1 in
       let b2 = normalize_equalities b2 in
       match (is_id b1, is_id b2) with
       | None, None -> (b1, b2)
       | None, Some _ -> (b2, b1)
       | Some _, None -> (b1, b2)
       | Some x1, Some x2 ->
           if le_annotated_identifier_notype x1 x2 then (b1, b2) else (b2, b1))
      |> fun (b1, b2) -> Binop (Equal, b1, b2) |> wrap_in_b
  | Id _ | ValI _ | ValB _ | ValR _ -> b
  | Unop (op, b') -> Unop (op, normalize_equalities b') |> wrap_in_b
  | Binop (op, b1, b2) ->
      Binop (op, normalize_equalities b1, normalize_equalities b2) |> wrap_in_b
  | TernaryOp (bg, b1, b2) ->
      TernaryOp
        ( normalize_equalities bg,
          normalize_equalities b1,
          normalize_equalities b2 )
      |> wrap_in_b
  | MarginalEq (_, _, _) | ProbOf (_, _) -> b

(** Lift all existential quantifiers in the current bunch at the top of the
    bunch. *)
let rec lift_exists_bunch (p : assertion) : assertion =
  let new_names, _, p = lift_exists_one (fv p) p in
  List.fold new_names ~init:p ~f:(fun p' (x, tau_x) ->
      Exist (x, tau_x, p') |> aoat)

(* The var_set is set of names already in use. Returns the new variables found,
   the new variables set (that is vars_set + found variables) and the new
   assertion without existentials *)
and lift_exists_one (vars_set : var_set) (p : assertion) :
    var_type definitions * var_set * assertion =
  match p.p with
  | Pure _ | Sure _ | Dist _ | Relational _ | Conditioning _ -> ([], vars_set, p)
  | And ps ->
      let new_names, vars_set', ps' =
        List.fold ps ~init:([], vars_set, []) ~f:lift_list_folder
      in
      (new_names, vars_set', And ps' |> aoat)
  | Star ps ->
      let new_names, vars_set', ps' =
        List.fold ps ~init:([], vars_set, []) ~f:lift_list_folder
      in
      (new_names, vars_set', Star ps' |> aoat)
  | Exist (x, tau, p') ->
      List.fold
        [ (x, tau) ]
        ~init:([], vars_set, p')
        ~f:(fun (names, vars_set, p') (x, tau_x) ->
          if Set.mem vars_set x then
            let new_x = fresh_name ~prefix:x vars_set in
            let annotated_new_x =
              {
                id = new_x;
                tau = { var_type = tau_x; qualifier = VarExistential };
                idx = None;
              }
            in
            ( (new_x, tau_x) :: names,
              Set.add vars_set new_x,
              rename_variable x annotated_new_x p' )
          else ((x, tau_x) :: names, Set.add vars_set x, p'))

(* Utility functions for lift_exists_one *)
and lift_list_folder (names, vars, ps) (p : assertion) =
  let new_names, vars', p' = lift_exists_one vars p in
  (new_names @ names, vars', p' :: ps)
