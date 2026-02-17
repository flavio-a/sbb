(* This file contains some static checks applied to the parser *)

open Types
open Expr
open Assertions
open Program_states
open Base
open Base.Or_error.Let_syntax

let is_program_variable_type (tau : annotated_var_type) : bool =
  equal_var_qualifier tau.qualifier VarProgram

let is_program_variable (context : variables_types) (id : identifier) : bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> false

let get_identifier_idx : int option -> int = Option.value ~default:1

let is_universal_variable (v : annotated_var_type) : bool =
  match v.qualifier with VarUniversal _ -> true | _ -> false

let get_universal_variables : variables_types -> variables_types =
  List.filter ~f:(fun (_, v) -> is_universal_variable v)

let and_to_list (p : assertion) : assertion list =
  match p.p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p.p with Star ps -> ps | _ -> [ p ]

let assertion_of_assertion_tree (p : assertion_tree) : assertion = { p }

let is_distribution_id (mu : distribution) : bool =
  match mu with
  | Id _ -> true
  | BernoulliF _ | BernoulliI _ | Uniform _ -> false

(** Guesses the support of a distribution given its type *)
let support_of_distribution_type (tau : var_type) : distribution_support =
  match tau with
  | TDistribution TBoolean -> Finite (FSBoolean (true, true))
  | TDistribution (TIntegerBounded n) ->
      Finite (FSInteger (List.init n ~f:Fn.id))
  | TDistribution TInteger -> Infinite IntegerI
  | TDistribution TReal -> Infinite RealI
  | _ -> raise (Invalid_argument "Didn't this type check???")

(** The support of a distribution *)
let support_of_distribution (mu : distribution) : distribution_support =
  match mu with
  | BernoulliF p -> Finite (FSBoolean (Float.( < ) p 1.0, Float.( > ) p 0.0))
  | BernoulliI _ -> Finite (FSBoolean (true, true))
  | Uniform n -> Finite (FSInteger (List.init n ~f:Fn.id))
  | Id { tau; _ } -> support_of_distribution_type tau.var_type

(** The support of a finite distribution given the return type *)
let rec support_of_finite_distribution_type (tau : basic_var_type) :
    finite_distribution_support Or_error.t =
  match tau with
  | TBoolean -> return (FSBoolean (true, true))
  | TIntegerBounded n -> return (FSInteger (List.init n ~f:Fn.id))
  | TInteger | TReal ->
      Or_error.error_string "Distribution doesn't have (known) finite support"
  | TPair (tau1, tau2) ->
      support_of_finite_distribution_type tau1 >>= fun supp1 ->
      support_of_finite_distribution_type tau2 >>= fun supp2 ->
      return (FSPair (supp1, supp2))

(** The support of a distribution that is known to be finite *)
let support_of_finite_distribution (mu : distribution) :
    finite_distribution_support =
  match mu with
  | BernoulliF p -> FSBoolean (Float.( < ) p 1.0, Float.( > ) p 0.0)
  | BernoulliI _ -> FSBoolean (true, true)
  | Uniform n -> FSInteger (List.init n ~f:Fn.id)
  | Id { tau; _ } -> (
      match tau.var_type with
      | TBasic t -> support_of_finite_distribution_type t |> Or_error.ok_exn
      | TDistribution _ ->
          raise (Failure "Can't have a distribution of distributions"))

(** The list of all values in a finite distribution support *)
let rec all_support (supp : finite_distribution_support) :
    Program_states.value list =
  match supp with
  | FSBoolean (t, f) ->
      [
        Option.some_if t (Program_states.BooleanV true);
        Option.some_if f (Program_states.BooleanV false);
      ]
      |> List.concat_map ~f:Option.to_list
  | FSInteger vs -> List.map vs ~f:(fun v -> Program_states.IntegerV v)
  | FSPair (supp1, supp2) ->
      List.cartesian_product (all_support supp1) (all_support supp2)
      |> List.map ~f:(fun (v1, v2) -> PairV (v1, v2))

(** The output type of a distribution. *)
let output_type_of_distribution (mu : distribution) : basic_var_type =
  match mu with
  | BernoulliF _ | BernoulliI _ -> TBoolean
  | Uniform _ -> TInteger
  | Id { tau; _ } -> (
      match tau.var_type with
      | TDistribution t -> t
      | _ -> failwith "Shouldn't happen if it typechecks")
