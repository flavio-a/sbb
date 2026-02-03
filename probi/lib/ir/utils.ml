(* This file contains some static checks applied to the parser *)

open Expr
open Assertions
open Program_states
open Base

let is_program_variable_type (tau : annotated_var_type) : bool =
  equal_var_qualifier tau.qualifier VarProgram

let is_program_variable (context : variables_types) (id : identifier) : bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> false

let is_universal_variable (v : annotated_var_type) : bool =
  match v.qualifier with VarUniversal _ -> true | _ -> false

let get_universal_variables : variables_types -> variables_types =
  List.filter ~f:(fun (_, v) -> is_universal_variable v)

let typed_aexpr_of_value (v : value) : typed_aexpr =
  match v with
  | BooleanV b -> { expr = ValB b; tau = TBoolean }
  | IntegerV n -> { expr = ValI n; tau = TInteger }
  | RealV x -> { expr = ValR x; tau = TReal }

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
  | TDistribution TBoolean -> Finite (Boolean (true, true))
  | TDistribution TInteger -> Infinite IntegerI
  | TDistribution TReal -> Infinite RealI
  | _ -> raise (Invalid_argument "Didn't this type check???")

(** The support of a distribution *)
let support_of_distribution (mu : distribution) : distribution_support =
  match mu with
  | BernoulliF p -> Finite (Boolean (Float.( < ) p 1.0, Float.( > ) p 0.0))
  | BernoulliI _ -> Finite (Boolean (true, true))
  | Uniform n -> Finite (IntegerF (List.init n ~f:(fun x -> x)))
  | Id { id = _; tau } -> support_of_distribution_type tau.var_type

(** The support of a distribution that is known to be finite *)
let support_of_finite_distribution (mu : distribution) :
    finite_distribution_support =
  match mu with
  | BernoulliF p -> Boolean (Float.( < ) p 1.0, Float.( > ) p 0.0)
  | BernoulliI _ -> Boolean (true, true)
  | Uniform n -> IntegerF (List.init n ~f:(fun x -> x))
  | Id _ ->
      raise (Failure "Identifier distribution can't be (known) finite support")

(** The list of all values in a finite distribution support *)
let all_support (supp : finite_distribution_support) : Program_states.value list
    =
  match supp with
  | Boolean (t, f) ->
      [
        Option.some_if t (Program_states.BooleanV true);
        Option.some_if f (Program_states.BooleanV false);
      ]
      |> List.concat_map ~f:Option.to_list
  | IntegerF is -> List.map is ~f:(fun v -> Program_states.IntegerV v)

(** The output type of a distribution. *)
let output_type_of_distribution (mu : distribution) : basic_var_type =
  match mu with
  | BernoulliF _ | BernoulliI _ -> TBoolean
  | Uniform _ -> TInteger
  | Id { id = _; tau } -> (
      match tau.var_type with
      | TDistribution t -> t
      | _ -> failwith "Shouldn't happen if it typechecks")
