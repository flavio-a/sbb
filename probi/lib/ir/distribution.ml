(* Internal representation (IR) for distributions *)

open Types
open Program_states
open Freevars
open Base
open Base.Or_error.Let_syntax

(* Distributions *)
type distribution =
  | BernoulliF of float [@printer fun fmt p -> fprintf fmt "Ber(%.2f)" p]
  | BernoulliI of annotated_identifier
      [@printer fun fmt x -> fprintf fmt "Ber(%s)" x.id]
  | Uniform of int [@printer fun fmt n -> fprintf fmt "U(%n)" n]
  | DeltaV of value [@printer fun fmt v -> fprintf fmt "ẟ(%s)" (show_value v)]
  | DeltaI of annotated_identifier
      [@printer fun fmt x -> fprintf fmt "ẟ(%s)" x.id]
  | IndepProd of distribution * distribution
      [@printer
        fun fmt (mu1, mu2) ->
          fprintf fmt "%s ⊗ %s" (show_distribution mu1) (show_distribution mu2)]
  | Marginal of distribution * int list
      [@printer
        fun fmt (mu, idx_list) ->
          fprintf fmt "marginal(%s)[%s]" (show_distribution mu)
            (List.map idx_list ~f:Int.to_string |> String.concat ~sep:", ")]
  | Id of annotated_identifier [@printer fun fmt d -> fprintf fmt "%s" d.id]
[@@deriving eq, show { with_path = false }]

type finite_distribution_support =
  | FSBoolean of (bool * bool)
  | FSInteger of int list
  | FSPair of finite_distribution_support * finite_distribution_support
[@@deriving eq]

type infinite_distribution_support = IntegerI | RealI [@@deriving eq]

type distribution_support =
  | Finite of finite_distribution_support
  | Infinite of infinite_distribution_support
[@@deriving eq]

(* Utility functions *)

let is_distribution_id (mu : distribution) : annotated_identifier option =
  match mu with Id x -> Some x | _ -> None

let rec flatten_finite_distribution_support (supp : finite_distribution_support)
    : finite_distribution_support list =
  match supp with
  | FSPair (supp1, supp2) ->
      flatten_finite_distribution_support supp1
      @ flatten_finite_distribution_support supp2
  | FSBoolean _ | FSInteger _ -> [ supp ]

let rec pack_list_finite_distribution_support
    (supps : finite_distribution_support list) : finite_distribution_support =
  match supps with
  | [] -> failwith "can't pack an empty list of supports"
  | [ x ] -> x
  | x :: xs -> FSPair (x, pack_list_finite_distribution_support xs)

(** The output type of a distribution. *)
let rec output_type_of_distribution (mu : distribution) : basic_var_type =
  match mu with
  | BernoulliF _ | BernoulliI _ -> TBoolean
  | Uniform n -> TIntegerBounded n
  | DeltaV v -> get_type v
  | DeltaI x ->
      get_basic_type x.tau.var_type
      |> Option.value_exn
           ~message:
             (Printf.sprintf
                "Trying to extract basic type from a distribution variable %s: \
                 %s (shouldn't happen if it typechecks)"
                x.id
                (show_annotated_var_type x.tau))
  | IndepProd (mu1, mu2) ->
      TPair (output_type_of_distribution mu1, output_type_of_distribution mu2)
  | Marginal (mu, idx_list) ->
      let full_type = flatten_pair_types (output_type_of_distribution mu) in
      List.map idx_list ~f:(List.nth_exn full_type) |> pack_list_type
  | Id { tau; _ } ->
      get_distribution_output_type tau.var_type
      |> Option.value_exn
           ~message:
             (Printf.sprintf
                "Trying to extract output type from a non-distribution \
                 variable %s: %s (shouldn't happen if it typechecks)"
                (show_distribution mu)
                (show_annotated_var_type tau))

(** Support of a distribution type (best-effor over-approximation) *)
let support_of_distribution_type (tau : var_type) : distribution_support =
  match tau with
  | TDistribution TBoolean -> Finite (FSBoolean (true, true))
  | TDistribution (TIntegerBounded n) ->
      Finite (FSInteger (List.init n ~f:Fn.id))
  | TDistribution TInteger -> Infinite IntegerI
  | TDistribution TReal -> Infinite RealI
  | _ -> raise (Invalid_argument "Didn't this type check???")

(** Support of a finite distribution type (best-effor over-approximation) *)
let rec support_of_finite_distribution_type (tau : basic_var_type) :
    finite_distribution_support Or_error.t =
  match tau with
  | TBoolean -> return (FSBoolean (true, true))
  | TIntegerBounded n -> return (FSInteger (List.init n ~f:Fn.id))
  | TInteger | TReal ->
      Or_error.error_string "Distribution doesn't have (known) finite support"
  | TPair (tau1, tau2) ->
      let%bind supp1 = support_of_finite_distribution_type tau1 in
      let%bind supp2 = support_of_finite_distribution_type tau2 in
      return (FSPair (supp1, supp2))

(** Support of a delta *)
let rec support_of_delta (v : value) : finite_distribution_support =
  match v with
  | BooleanV b -> FSBoolean (not b, b)
  | IntegerV n -> FSInteger [ n ]
  | RealV _ -> failwith "can't have a delta of a real value"
  | PairV (v1, v2) -> FSPair (support_of_delta v1, support_of_delta v2)

(** Support of a distribution *)
let support_of_distribution (mu : distribution) : distribution_support =
  match mu with
  | BernoulliF p -> Finite (FSBoolean (Float.( > ) p 0.0, Float.( < ) p 1.0))
  | BernoulliI _ -> Finite (FSBoolean (true, true))
  | Uniform n -> Finite (FSInteger (List.init n ~f:Fn.id))
  | DeltaV v -> Finite (support_of_delta v)
  | DeltaI x -> (
      (* TODO this may be too coarse, could bit us later *)
      let tau =
        get_basic_type x.tau.var_type
        |> Option.value_exn ~message:"Shouldn't happen if it typechecks"
      in
      match support_of_finite_distribution_type tau with
      | Ok supp -> Finite supp
      | Error _ -> (
          match tau with
          | TInteger -> Infinite IntegerI
          | TReal -> Infinite RealI
          | TBoolean | TIntegerBounded _ | TPair _ ->
              failwith "Didn't this type check???"))
  | IndepProd (_mu1, _mu2) -> failwith "not implemented"
  | Marginal (_mu, _idx_list) -> failwith "not implemented"
  | Id { tau; _ } -> support_of_distribution_type tau.var_type

(** Support of a finite distribution *)
let rec support_of_finite_distribution (mu : distribution) :
    finite_distribution_support Or_error.t =
  match mu with
  | BernoulliF p -> return (FSBoolean (Float.( > ) p 0.0, Float.( < ) p 1.0))
  | BernoulliI _ -> return (FSBoolean (true, true))
  | Uniform n -> return (FSInteger (List.init n ~f:Fn.id))
  | DeltaV v -> return (support_of_delta v)
  | DeltaI x ->
      let tau =
        get_basic_type x.tau.var_type
        |> Option.value_exn ~message:"Shouldn't happen if it typechecks"
      in
      support_of_finite_distribution_type tau
  | IndepProd (mu1, mu2) ->
      let%bind supp1 = support_of_finite_distribution mu1 in
      let%bind supp2 = support_of_finite_distribution mu2 in
      return (FSPair (supp1, supp2))
  | Marginal (mu, idx_list) ->
      let%map all_supps =
        support_of_finite_distribution mu
        >>| flatten_finite_distribution_support
      in
      List.map ~f:(List.nth_exn all_supps) idx_list
      |> pack_list_finite_distribution_support
  | Id { tau; _ } -> (
      match tau.var_type with
      | TBasic _ -> raise (Failure "This shouldn't happen if it typechecks")
      | TDistribution t -> support_of_finite_distribution_type t)

(** Compute the size of a finite support. It is guaranteed that `size_support
    supp == List.length (all_support supp)` *)
let rec size_support (supp : finite_distribution_support) : int =
  match supp with
  | FSBoolean (f, t) -> List.filter [ f; t ] ~f:Fn.id |> List.length
  | FSInteger vs -> List.length vs
  | FSPair (supp1, supp2) -> size_support supp1 * size_support supp2

(** The list of all values in a finite distribution support *)
let rec all_support (supp : finite_distribution_support) :
    Program_states.value list =
  match supp with
  | FSBoolean (f, t) ->
      [
        Option.some_if f (Program_states.BooleanV false);
        Option.some_if t (Program_states.BooleanV true);
      ]
      |> List.concat_map ~f:Option.to_list
  | FSInteger vs -> List.map vs ~f:(fun v -> Program_states.IntegerV v)
  | FSPair (supp1, supp2) ->
      List.cartesian_product (all_support supp1) (all_support supp2)
      |> List.map ~f:(fun (v1, v2) -> PairV (v1, v2))

(** Gets n-th value in the support, as sorted in all_support. It is guaranteed
    that `nth_support supp i == List.nth_exn (all_support supp) i` *)
let nth_support (supp : finite_distribution_support) :
    int -> Program_states.value =
  List.nth_exn (all_support supp)

let is_finite_support (mu : distribution) : bool =
  support_of_finite_distribution mu |> Or_error.is_ok

let rec fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty
  | BernoulliI x -> singleton x.id
  | DeltaI x -> singleton x.id
  | Uniform _ | DeltaV _ -> empty
  | IndepProd (mu1, mu2) -> union (fv_distribution mu1) (fv_distribution mu2)
  | Marginal (mu, _) -> fv_distribution mu
  | Id x -> singleton x.id

let rec fv_annotated_distribution (mu : distribution) :
    annotated_identifier list =
  match mu with
  | BernoulliF _ -> []
  | BernoulliI x | Id x | DeltaI x -> [ x ]
  | Uniform _ | DeltaV _ -> []
  | IndepProd (mu1, mu2) ->
      let var1 = fv_annotated_distribution mu1 in
      let var2 = fv_annotated_distribution mu2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | Marginal (mu, _) -> fv_annotated_distribution mu

(** Gets the list of existential variables in a distribution. *)
let get_distr_evars (mu : distribution) : annotated_identifier list =
  fv_annotated_distribution mu
  |> List.filter ~f:(fun id -> is_existential_variable id.tau)

(* Substitutions *)
let rename_var_distribution (oldx : identifier) (newx : annotated_identifier) :
    distribution -> distribution =
  let rec go mu =
    match mu with
    | BernoulliI x ->
        BernoulliI (if equal_identifier x.id oldx then newx else x)
    | Id x -> Id (if equal_identifier x.id oldx then newx else x)
    | DeltaI x -> DeltaI (if equal_identifier x.id oldx then newx else x)
    | IndepProd (mu1, mu2) -> IndepProd (go mu1, go mu2)
    | Marginal (mu, idx_list) -> Marginal (go mu, idx_list)
    | BernoulliF _ | Uniform _ | DeltaV _ -> mu
  in
  go

let replace_var_distribution (x : annotated_identifier) (v : value) :
    distribution -> distribution Or_error.t =
  let rec go mu =
    match mu with
    | BernoulliI y ->
        if equal_annotated_identifier x y then
          match v with
          | RealV v -> return (BernoulliF v)
          | _ -> failwith "Shouldn't happen if it typechecks"
        else return mu
    | Id y ->
        if equal_annotated_identifier x y then
          Or_error.error_string "Can't replace a distribution variable"
        else return mu
    | DeltaI y ->
        return (if equal_annotated_identifier x y then DeltaV v else mu)
    | IndepProd (mu1, mu2) ->
        let%bind mu1' = go mu1 in
        let%bind mu2' = go mu2 in
        return (IndepProd (mu1', mu2'))
    | Marginal (mu, idx_list) ->
        let%map mu' = go mu in
        Marginal (mu', idx_list)
    | BernoulliF _ | Uniform _ | DeltaV _ -> return mu
  in
  go

let replace_distr_distribution (x : annotated_identifier) (eta : distribution) :
    distribution -> distribution Or_error.t =
  let rec go (mu : distribution) =
    match mu with
    | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _ -> return mu
    | IndepProd (mu1, mu2) ->
        let%bind mu1 = go mu1 in
        let%bind mu2 = go mu2 in
        IndepProd (mu1, mu2) |> return
    | Marginal (mu, idx_list) ->
        let%map mu' = go mu in
        Marginal (mu', idx_list)
    | Id y -> (if equal_annotated_identifier x y then eta else mu) |> return
  in
  go
