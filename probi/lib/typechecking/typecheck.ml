(* Basic type-checking: makes sure all definitions are bound enough *)

open Parsing.Ast
open Parsing.File_parsing
open Parsing.Ast_printer

type ok_or_error = (unit, string) result

let ( let* ) = Result.bind

let monad_then (a : ('a, 'e) result) (b : ('b, 'e) result) : ('b, 'e) result =
  let* _ = a in
  b

let ( >> ) = monad_then
(* let ( >>= ) = Result.bind *)

(** Check that one distribution is correctly defined given some variable typings
    and some other distribution definitions. *)
let check_single_distribution_definitions (var_types : variables_types)
    (defs : distribution_definitions) (mu : distribution) : ok_or_error =
  match mu with
  | BernoulliF p ->
      if 0.0 <= p && p <= 1.0 then Ok ()
      else
        Error
          (Format.sprintf "The probability of %s should be between 0 and 1"
             (string_of_distribution mu))
  | BernoulliI i -> (
      try
        if List.assoc i var_types == Float then Ok ()
        else
          Error
            (Format.sprintf "The probability of %s should be a float variables"
               (string_of_distribution mu))
      with Not_found ->
        Error
          (Format.sprintf "Variable %s is not declared in distribution %s" i
             (string_of_distribution mu)))
  | Uniform _ -> Ok ()
  | Id i ->
      if List.mem_assoc i defs then Ok ()
      else Error (Format.sprintf "Distribution %s is not defined" i)

(** Checks that a list of distribution definitions works with respect to a given
    variable typing (non-recursive definitions only, must be sorted) *)
let check_distribution_definitions (var_types : variables_types)
    (defs : distribution_definitions) : ok_or_error =
  let fold_fun prev_defs (i, mu) =
    let* prev_defs' = prev_defs in
    Result.map_error
      (fun e -> "Error in definition of distribution " ^ i ^ ": " ^ e)
      (check_single_distribution_definitions var_types prev_defs' mu)
    >> Ok ((i, mu) :: prev_defs')
  in
  List.fold_left fold_fun (Ok []) defs |> Result.map (fun _ -> ())

(* TODO improve typechecking on expressions *)

(** Check that an arithmetic expression is correctly defined given some variable
    typings. *)
let rec typecheck_aexp (var_types : variables_types) (a : aexpr) : ok_or_error =
  match a with
  | Id x ->
      if List.mem_assoc x var_types then Ok ()
      else
        Error
          (Format.sprintf "Variable " ^ x
         ^ " is not defined in arithmetic expression")
  | Val _ -> Ok ()
  | Plus (a1, a2) -> typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | Minus (a1, a2) -> typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | Times (a1, a2) -> typecheck_aexp var_types a1 >> typecheck_aexp var_types a2

(** Check that a boolean expression is correctly defined given some variable
    typings. *)
let rec typecheck_bexp (var_types : variables_types) (b : bexpr) : ok_or_error =
  match b with
  | Equal (a1, a2) -> typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | NotEqual (a1, a2) ->
      typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | LessOrEqual (a1, a2) ->
      typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | LessThan (a1, a2) ->
      typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | GreaterOrEqual (a1, a2) ->
      typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | GreaterThan (a1, a2) ->
      typecheck_aexp var_types a1 >> typecheck_aexp var_types a2
  | BAnd (b1, b2) -> typecheck_bexp var_types b1 >> typecheck_bexp var_types b2
  | BOr (b1, b2) -> typecheck_bexp var_types b1 >> typecheck_bexp var_types b2

(** Compute the output type of a distribution given variables and (other)
    distributions definitions *)
let rec output_type (var_types : variables_types)
    (distr_defs : distribution_definitions) (mu : distribution) :
    (var_type, string) result =
  match mu with
  | BernoulliF _ -> Ok Boolean
  | BernoulliI _ -> Ok Boolean
  | Uniform _ -> Ok Integer
  | Id i -> (
      match List.assoc_opt i distr_defs with
      | Some mu' -> output_type var_types distr_defs mu'
      | None -> (
          match List.assoc_opt i var_types with
          | Some (Distribution t) -> Ok t
          | Some _ -> Error ("Variable " ^ i ^ " does not define a distribution")
          | None -> Error ("Variable " ^ i ^ " is not defined")))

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
  | Pure b -> typecheck_bexp var_types b
  | And (p, q) -> check_one_recursive p >> check_one_recursive q
  | Star (p, q) -> check_one_recursive p >> check_one_recursive q
  | Exist (x, t, p) ->
      check_single_assertion_definitions ((x, t) :: var_types) distr_defs defs p
  | Dist (a, _i, mu) ->
      typecheck_aexp var_types a
      >> check_single_distribution_definitions var_types distr_defs mu
  | Sure (b, _i) -> typecheck_bexp var_types b
  | Conditioning (mu, v, p) ->
      let* v_type = output_type var_types distr_defs mu in
      check_single_assertion_definitions ((v, v_type) :: var_types) distr_defs
        defs p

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

let typecheck_parsed_file (f : parsed_file) : ok_or_error =
  let vt = f.variables_types in
  let dd = f.distribution_definitions in
  Result.map_error
    (fun e -> "Error in distribution definitions: " ^ e)
    (check_distribution_definitions vt dd)
  >> check_assertion_definitions vt dd f.assertion_definitions
  >> check_single_assertion_definitions vt dd f.assertion_definitions f.p
  >> check_single_assertion_definitions vt dd f.assertion_definitions f.q
