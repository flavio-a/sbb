(* Basic type-checking: makes sure all definitions are bound enough *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
module APrinter = Ast.Printer
open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Base
open Base.Or_error

let aoat = Ir.Utils.assertion_of_assertion_tree

let and_to_list (p : assertion) : assertion list =
  match p.p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p.p with Star ps -> ps | _ -> [ p ]

(** Flattens nested * and /\ *)
let rec flatten_and_star (p : assertion) : assertion =
  match p.p with
  | Pure _ -> p
  | Dist _ -> p
  | Sure _ -> p
  | Exist (x, t, p') -> Exist (x, t, flatten_and_star p') |> aoat
  | Conditioning { p; eta; v; exprs } ->
      Conditioning { p = flatten_and_star p; eta; v; exprs } |> aoat
  | And ps ->
      And (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:and_to_list)
      |> aoat
  | Star ps ->
      Star
        (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:star_to_list)
      |> aoat
  | Relational _ -> p

(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)
let rec bunched_assertions (p : assertion) : assertion list =
  match p.p with
  | And ps | Star ps -> List.concat_map ~f:bunched_assertions ps
  | Pure _ | Exist _ | Sure _ | Conditioning _ | Relational _ | Dist _ -> [ p ]

(** Splits expr b in a list of exprs that are conjoined in b. Used to implement
    |b1 /\ b2| = |b1| * |b2| *)
let rec split_sure (b : typed_expr) : typed_expr list =
  match b.expr with
  | Binop (And, b1, b2) -> List.concat_map ~f:split_sure [ b1; b2 ]
  | Binop _ | Id _ | ValI _ | ValB _ | ValR _ | Unop _ | TernaryOp _ -> [ b ]

(* Checks if p has the shape |E = v|. Returns Some E if true, None otherwise *)
let match_partition_expression (v : identifier) (p : assertion) :
    typed_expr option =
  let is_v (a : typed_expr) : bool =
    match a.expr with Id x -> equal_identifier v x.id | _ -> false
  in
  match p.p with
  | Sure { expr = Binop (Equal, a1, a2); _ } ->
      if is_v a1 then Some a2 else if is_v a2 then Some a1 else None
  | _ -> None

(** Check that one assertion is correctly defined given some variable typings,
    some other assertion definitions, and convert it to IR. *)
let check_single_assertion_definitions (var_types : variables_types)
    (defs : assertion definitions) (p : ASyntax.assertion) :
    assertion Or_error.t =
  let rec go (var_types : variables_types) (p : ASyntax.assertion) :
      assertion Or_error.t =
    match p with
    | Id q -> (
        match List.Assoc.find ~equal:equal_identifier defs q with
        | Some q_def -> return q_def
        | None -> errorf "Variable %s is not defined, should be an assertion" q)
    | Pure b ->
        Expr.convert_bexpr ~disallowed_qualifiers:[ VarProgram ] var_types None
          b
        >>| fun b -> Pure b |> aoat
    | And ps ->
        List.map ~f:(go var_types) ps |> Or_error.all >>| fun ps ->
        And ps |> aoat
    | Star ps ->
        List.map ~f:(go var_types) ps |> Or_error.all >>| fun ps ->
        Star ps |> aoat
    | Exist (x, t, p) ->
        go
          (List.Assoc.add ~equal:equal_identifier var_types x
             { var_type = Types.convert_var_type t; qualifier = VarExistential })
          p
        >>| fun p -> Exist (x, Types.convert_var_type t, p) |> aoat
    | Dist ((a, i), mu) ->
        Expr.convert_aexpr var_types (Some i) a >>= fun a ->
        Expr.convert_distribution var_types mu >>= fun mu ->
        let mu_ot = Ir.Distribution.output_type_of_distribution mu in
        if equal_basic_var_type mu_ot a.tau then return (Dist (a, mu) |> aoat)
        else
          errorf "(%s : %s) ~ (%s : %s), but they have different types"
            (show_expr a.expr)
            (show_basic_var_type a.tau)
            (show_distribution mu)
            (show_basic_var_type mu_ot)
    | Sure (b, i) ->
        Expr.convert_bexpr var_types (Some i) b >>| fun b ->
        Star (List.map ~f:(fun b -> Sure b |> aoat) (split_sure b)) |> aoat
    | Conditioning (eta, v, p) ->
        Expr.convert_distribution var_types eta >>= fun eta ->
        let eta_ot = Ir.Distribution.output_type_of_distribution eta in
        go
          (List.Assoc.add ~equal:equal_identifier var_types v
             { var_type = TBasic eta_ot; qualifier = VarConditioning })
          p
        >>| fun p ->
        Conditioning
          {
            p;
            eta;
            v;
            exprs =
              p |> bunched_assertions
              |> List.filter_map ~f:(match_partition_expression v);
          }
        |> aoat
    | Relational bi ->
        Expr.convert_indexed_bexpr var_types bi >>| fun bi ->
        Relational bi |> aoat
    | Own _ -> error_string "own not implemented yet"
  in
  go var_types p >>| flatten_and_star

(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *)
let check_assertion_definitions (var_types : variables_types)
    (defs : ATypes.assertion_definitions) : assertion definitions Or_error.t =
  let fold_fun (prev_defs : assertion definitions Or_error.t) (i, d) :
      assertion definitions Or_error.t =
    prev_defs >>= fun prev_defs ->
    tag
      ~tag:("Error in definition of assertion " ^ i)
      (check_single_assertion_definitions var_types prev_defs d)
    >>| fun d -> (i, d) :: prev_defs
  in
  List.fold ~f:fold_fun ~init:(Ok []) defs

let convert_assertion = check_single_assertion_definitions

let convert_assertion_exn (var_types : variables_types)
    (defs : assertion definitions) (p : Ast.Syntax.assertion) : assertion =
  convert_assertion var_types defs p |> Or_error.ok_exn
