(* Basic type-checking: makes sure all definitions are bound enough *)

open Assertions.Syntax
open Assertions.Types
open Assertions.Printer
open Base
open Base.Or_error

let sprintf = Stdlib.Format.sprintf

(** Check that one distribution is correctly defined given some variable typings
    and some other distribution definitions, and compute its output type. *)
let rec distribution_output_type (var_types : variables_types)
    (distr_defs : distribution_definitions) (mu : distribution) :
    basic_var_type t =
  match mu with
  | BernoulliF p ->
      if Float.between ~low:0.0 ~high:1.0 p then Ok Boolean
      else
        error_string
          (sprintf "The probability of %s should be between 0 and 1"
             (string_of_distribution mu))
  | BernoulliI i -> (
      match List.Assoc.find ~equal:String.equal var_types i with
      | Some { var_type = Basic Real; qualifier = VarUniversal } -> Ok Boolean
      | Some { var_type = Basic Real; qualifier = _ } ->
          error_string
            ("Variable " ^ i ^ " must be a universally quantified variable")
      | Some _ ->
          error_string
            (sprintf "The probability %s of %s should be a real variable" i
               (string_of_distribution mu))
      | None ->
          error_string
            (sprintf "Variable %s is not declared in distribution %s" i
               (string_of_distribution mu)))
  | Uniform _ -> Ok Integer
  | Id i -> (
      match List.Assoc.find ~equal:String.equal distr_defs i with
      | Some mu' -> distribution_output_type var_types distr_defs mu'
      | None -> (
          match List.Assoc.find ~equal:String.equal var_types i with
          | Some { var_type = Distribution t; _ } -> Ok t
          | Some _ ->
              error_string ("Variable " ^ i ^ " does not define a distribution")
          | None -> error_string ("Variable " ^ i ^ " is not defined")))

(** Checks that a list of distribution definitions works with respect to a given
    variable typing (non-recursive definitions only, must be sorted) *)
let check_distribution_definitions (var_types : variables_types)
    (defs : distribution_definitions) : unit Or_error.t =
  let fold_fun prev_defs (i, mu) : 'a t =
    prev_defs >>= fun prev_defs ->
    tag
      ~tag:("Error in definition of distribution " ^ i)
      (distribution_output_type var_types prev_defs mu)
    >>= fun _ -> Ok ((i, mu) :: prev_defs)
  in
  List.fold ~f:fold_fun ~init:(Ok []) defs |> Result.map ~f:(Base.Fn.const ())

(** Check that one assertion is correctly defined given some variable typings,
    some distribution definitions and some other assertion definitions. *)
let rec check_single_assertion_definitions (var_types : variables_types)
    (distr_defs : distribution_definitions) (defs : assertion_definitions)
    (p : assertion) : unit Or_error.t =
  let check_one_recursive =
    check_single_assertion_definitions var_types distr_defs defs
  in
  match p with
  | Id q -> (
      match List.Assoc.find ~equal:String.equal defs q with
      | Some qa -> check_one_recursive qa
      | None ->
          error_string
            ("Variable " ^ q ^ " is not defined, should be an assertion"))
  | Pure b -> Bexp.typecheck var_types b
  | And ps | Star ps -> combine_errors_unit (List.map ~f:check_one_recursive ps)
  | Exist (x, t, p) ->
      check_single_assertion_definitions
        ((x, { var_type = t; qualifier = VarExistential }) :: var_types)
        distr_defs defs p
  | Dist ((a, _i), mu) ->
      Aexp.typecheck var_types a >>= fun a_t ->
      distribution_output_type var_types distr_defs mu >>= fun d_t ->
      if equal_basic_var_type a_t d_t then Ok ()
      else
        error_string
          (sprintf
             "%s but (%s : %s) while (%s : %s) - they must have the same type"
             (string_of_assertion var_types p)
             (string_of_aexpr a)
             (string_of_basic_var_type a_t)
             (string_of_distribution mu)
             (string_of_basic_var_type d_t))
  | Sure (b, _i) -> Bexp.typecheck var_types b
  | Conditioning (mu, v, p) ->
      distribution_output_type var_types distr_defs mu >>= fun v_type ->
      check_single_assertion_definitions
        ((v, { var_type = Basic v_type; qualifier = VarConditioning })
        :: var_types)
        distr_defs defs p
  | Relational bi -> Bexp.indexed_typecheck var_types bi

(** Checks that a list of assertions definitions works with respect to given
    variable typings and distribution definitions (non-recursive definitions
    only, must be sorted) *)
let check_assertion_definitions (var_types : variables_types)
    (distr_defs : distribution_definitions) (defs : assertion_definitions) :
    unit Or_error.t =
  let fold_fun prev_defs (i, d) =
    prev_defs >>= fun prev_defs ->
    tag
      ~tag:("Error in definition of assertion " ^ i)
      (check_single_assertion_definitions var_types distr_defs prev_defs d)
    >>= fun _ -> Ok ((i, d) :: prev_defs)
  in
  List.fold ~f:fold_fun ~init:(Ok []) defs |> Result.map ~f:(Base.Fn.const ())
