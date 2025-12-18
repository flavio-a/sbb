(* Basic type-checking: makes sure all definitions are bound enough *)

open Assertions.Syntax
open Assertions.Types
open Assertions.Printer
open Utils.Result_monad

(** Check that one distribution is correctly defined given some variable typings
    and some other distribution definitions, and compute its output type. *)
let rec distribution_output_type (var_types : variables_types)
    (distr_defs : distribution_definitions) (mu : distribution) :
    (basic_var_type, string) result =
  match mu with
  | BernoulliF p ->
      if 0.0 <= p && p <= 1.0 then Ok Boolean
      else
        Error
          (Format.sprintf "The probability of %s should be between 0 and 1"
             (string_of_distribution mu))
  | BernoulliI i -> (
      match List.assoc_opt i var_types with
      | Some { var_type = Basic Real; universal = true } -> Ok Boolean
      | Some { var_type = Basic Real; universal = false } ->
          Error ("Variable " ^ i ^ " must be a universally quantified variable")
      | Some _ ->
          Error
            (Format.sprintf "The probability %s of %s should be a real variable"
               i
               (string_of_distribution mu))
      | None ->
          Error
            (Format.sprintf "Variable %s is not declared in distribution %s" i
               (string_of_distribution mu)))
  | Uniform _ -> Ok Integer
  | Id i -> (
      match List.assoc_opt i distr_defs with
      | Some mu' -> distribution_output_type var_types distr_defs mu'
      | None -> (
          match List.assoc_opt i var_types with
          | Some { var_type = Distribution t; _ } -> Ok t
          | Some _ -> Error ("Variable " ^ i ^ " does not define a distribution")
          | None -> Error ("Variable " ^ i ^ " is not defined")))

(** Checks that a list of distribution definitions works with respect to a given
    variable typing (non-recursive definitions only, must be sorted) *)
let check_distribution_definitions (var_types : variables_types)
    (defs : distribution_definitions) : ok_or_error =
  let fold_fun prev_defs (i, mu) =
    let* prev_defs' = prev_defs in
    Result.map_error
      (fun e -> "Error in definition of distribution " ^ i ^ ": " ^ e)
      (distribution_output_type var_types prev_defs' mu)
    >> Ok ((i, mu) :: prev_defs')
  in
  List.fold_left fold_fun (Ok []) defs |> Result.map (fun _ -> ())

let make_var_type (t : var_type) : annotated_var_type =
  { var_type = t; universal = false }

(** Check that one assertion is correctly defined given some variable typings,
    some distribution definitions and some other assertion definitions. *)
let rec check_single_assertion_definitions (var_types : variables_types)
    (distr_defs : distribution_definitions) (defs : assertion_definitions)
    (p : assertion) : ok_or_error =
  let check_one_recursive =
    check_single_assertion_definitions var_types distr_defs defs
  in
  match p with
  | Id q -> (
      match List.assoc_opt q defs with
      | Some qa -> check_one_recursive qa
      | None ->
          Error ("Variable " ^ q ^ " is not defined, should be an assertion"))
  | Pure b -> Bexp.typecheck var_types b
  | And ps -> monad_iter check_one_recursive ps
  | Star ps -> monad_iter check_one_recursive ps
  | Exist (x, t, p) ->
      check_single_assertion_definitions
        ((x, make_var_type t) :: var_types)
        distr_defs defs p
  | Dist ((a, _i), mu) ->
      let* a_t = Aexp.typecheck var_types a in
      let* d_t = distribution_output_type var_types distr_defs mu in
      if a_t == d_t then Ok ()
      else
        Error
          (Format.sprintf
             "%s but (%s : %s) while (%s : %s) - they must have the same type"
             (string_of_assertion var_types p)
             (string_of_aexpr a)
             (string_of_basic_var_type a_t)
             (string_of_distribution mu)
             (string_of_basic_var_type d_t))
  | Sure (b, _i) -> Bexp.typecheck var_types b
  | Conditioning (mu, v, p) ->
      let* v_type = distribution_output_type var_types distr_defs mu in
      check_single_assertion_definitions
        ((v, make_var_type (Basic v_type)) :: var_types)
        distr_defs defs p
  | Relational bi -> Bexp.indexed_typecheck var_types bi

(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *)
let check_assertion_definitions (var_types : variables_types)
    (distr_defs : distribution_definitions) (defs : assertion_definitions) :
    ok_or_error =
  let fold_fun prev_defs (i, d) =
    let* prev_defs' = prev_defs in
    Result.map_error
      (fun e -> "Error in definition of assertion " ^ i ^ ": " ^ e)
      (check_single_assertion_definitions var_types distr_defs prev_defs' d)
    >> Ok ((i, d) :: prev_defs')
  in
  List.fold_left fold_fun (Ok []) defs |> Result.map (fun _ -> ())
