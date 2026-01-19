(* This file contains some static checks applied to the parser *)

open Syntax
open Types
open Base

let is_program_variable (context : Types.variables_types) (id : identifier) :
    bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> false

let get_universal_variables : Types.variables_types -> Types.variables_types =
  List.filter ~f:(fun (_, v) -> equal_var_qualifier v.qualifier VarUniversal)

let and_to_list (p : assertion) : assertion list =
  match p with And ps -> ps | _ -> [ p ]

let star_to_list (p : assertion) : assertion list =
  match p with Star ps -> ps | _ -> [ p ]

(** Flattens nested * and /\ *)
let rec flatten_and_star (p : assertion) : assertion =
  match p with
  | Id _ -> p
  | Pure _ -> p
  | Dist _ -> p
  | Sure _ -> p
  | Exist (x, t, p') -> Exist (x, t, flatten_and_star p')
  | Conditioning (mu, v, p') -> Conditioning (mu, v, flatten_and_star p')
  | And ps ->
      And (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:and_to_list)
  | Star ps ->
      Star
        (ps |> List.map ~f:flatten_and_star |> List.concat_map ~f:star_to_list)
  | Relational _ -> p

let is_distribution_id (mu : distribution) : bool =
  match mu with
  | Id _ -> true
  | BernoulliF _ | BernoulliI _ | Uniform _ -> false

(** Guesses the support of a distribution given its type *)
let support_of_distribution_type (tau : var_type) : distribution_support =
  match tau with
  | Distribution Boolean -> Finite (Boolean (true, true))
  | Distribution Integer -> Infinite IntegerI
  | Distribution Real -> Infinite RealI
  | _ -> raise (Invalid_argument "Didn't this type check???")

(** The support of a distribution *)
let support_of_distribution (context : variables_types) (mu : distribution) :
    distribution_support =
  match mu with
  | BernoulliF p -> Finite (Boolean (Float.( < ) p 1.0, Float.( > ) p 0.0))
  | BernoulliI _ -> Finite (Boolean (true, true))
  | Uniform n -> Finite (IntegerF (List.init n ~f:(fun x -> x)))
  | Id x ->
      support_of_distribution_type
        (List.Assoc.find_exn ~equal:String.equal context x).var_type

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

(** The output type of a distribution, without doing all the typecheck. *)
let output_type_of_distribution (var_types : variables_types)
    (mu : distribution) : basic_var_type =
  match mu with
  | BernoulliF _ | BernoulliI _ -> Boolean
  | Uniform _ -> Integer
  | Id i -> (
      match
        (List.Assoc.find_exn var_types i ~equal:equal_identifier).var_type
      with
      | Distribution t -> t
      | _ ->
          raise
            (Failure "Distribution variables doesn't have distribution type"))
