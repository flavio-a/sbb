(* Basic type-checking: makes sure all definitions are bound enough *)

module ASyntax = Ast.Syntax
module ATypes = Ast.Types
module APrinter = Ast.Printer
open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open Base
open Base.Or_error
open Base.Or_error.Let_syntax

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
let check_single_assertion_definitions (var_types : variables_environment)
    (defs : assertion definitions) (p : ASyntax.assertion) :
    assertion Or_error.t =
  let rec go var_types (p : ASyntax.assertion) : assertion Or_error.t =
    match p with
    | Id q -> (
        match List.Assoc.find ~equal:equal_identifier defs q with
        | Some q_def -> return q_def
        | None -> errorf "Variable %s is not defined, should be an assertion" q)
    | Pure b ->
        let%map b' =
          Expr.convert_bexpr ~disallowed_qualifiers:[ VarProgram ] var_types
            None b
        in
        Pure b' |> aoat
    | Sure (b, i) ->
        let%map b' = Expr.convert_bexpr var_types (Some i) b in
        Star (List.map ~f:(fun b -> Sure b |> aoat) (split_sure b')) |> aoat
    | And ps ->
        let%map ps' = List.map ~f:(go var_types) ps |> Or_error.all in
        And ps' |> aoat
    | Star ps ->
        let%map ps' = List.map ~f:(go var_types) ps |> Or_error.all in
        Star ps' |> aoat
    | Exist (x, t, p) ->
        let%map p' =
          go
            (List.Assoc.add ~equal:equal_identifier var_types x
               {
                 var_type = Types.convert_var_type t;
                 qualifier = VarExistential;
               })
            p
        in
        Exist (x, Types.convert_var_type t, p') |> aoat
    | Dist ((a, i), mu) ->
        let%bind a' = Expr.convert_aexpr var_types (Some i) a in
        let%bind mu' = Expr.convert_distribution var_types mu in
        let mu_ot = Ir.Distribution.output_type_of_distribution mu' in
        if is_same_type mu_ot a'.tau then return (Dist (a', mu') |> aoat)
        else
          errorf "(%s : %s) ~ (%s : Distr(%s)), but they have different types"
            (show_expr a'.expr)
            (show_basic_var_type a'.tau)
            (show_distribution mu')
            (show_basic_var_type mu_ot)
    | Conditioning (eta, v, p) ->
        let%bind eta' = Expr.convert_distribution var_types eta in
        let eta_ot = Ir.Distribution.output_type_of_distribution eta' in
        let%map p' =
          go
            (List.Assoc.add ~equal:equal_identifier var_types v
               { var_type = TBasic eta_ot; qualifier = VarConditioning })
            p
        in
        Conditioning
          {
            p = p';
            eta = eta';
            v;
            exprs =
              p' |> bunched_assertions
              |> List.filter_map ~f:(match_partition_expression v);
          }
        |> aoat
    | Relational bi ->
        let%map bi' = Expr.convert_indexed_bexpr var_types bi in
        Relational bi' |> aoat
    | Own (a, i) ->
        (* Desugar into exists mu . e ~ mu *)
        (* Convert ai *)
        let%map a' = Expr.convert_aexpr var_types (Some i) a in
        (* Get the new name *)
        let mu_name = fresh_name ~prefix:"mu_own" (vars_expr a') in
        let mu_type = TDistribution a'.tau in
        (* Annotated identifier for mu_own *)
        let mu_annotated =
          {
            id = mu_name;
            idx = None;
            tau = { var_type = mu_type; qualifier = VarExistential };
          }
        in
        (* Get the inner ai ~ mu_own *)
        let dist = Dist (a', Id mu_annotated) |> aoat in
        Exist (mu_name, mu_type, dist) |> aoat
  in
  go var_types p >>| simplify_and_star

(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *)
let check_assertion_definitions (var_types : variables_environment)
    (defs : ATypes.assertion_definitions) : assertion definitions Or_error.t =
  let fold_fun (prev_defs : assertion definitions Or_error.t) (i, d) :
      assertion definitions Or_error.t =
    let%bind prev_defs = prev_defs in
    let%map d' =
      tag
        ~tag:("Error in definition of assertion " ^ i)
        (check_single_assertion_definitions var_types prev_defs d)
    in
    (i, d') :: prev_defs
  in
  List.fold ~f:fold_fun ~init:(Ok []) defs

let convert_assertion = check_single_assertion_definitions
