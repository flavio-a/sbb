(* Description and utilities of SMT-solver states. *)

open Smt_utils
open Ir.Types
open Ir.Program_states
open Base

(** A probi value encoded for the SMT solver. Mirrors [basic_var_type]'s shape:
    either a single SMT term, or a pair of two (recursively) encoded values.
    Z3's OCaml bindings have no polymorphic/generic datatype sort (only the
    monomorphic [Z3.Datatype] API, which needs a name per pair-of-sorts and
    doesn't compose well with quantification over individual leaves), so a
    [TPair] isn't a single fused SMT term - it's an OCaml-level tree instead. *)
type encoded_value =
  | Scalar of Z3.Expr.expr
  | Pair of encoded_value * encoded_value

type accessors_association = (identifier, encoded_value) Hashtbl.t

let rec leaves (ev : encoded_value) : Z3.Expr.expr list =
  match ev with Scalar e -> [ e ] | Pair (a, b) -> leaves a @ leaves b

let rec equal_encoded (ctx : Z3.context) (a : encoded_value) (b : encoded_value)
    : Z3.Expr.expr =
  match (a, b) with
  | Scalar a, Scalar b -> Z3.Boolean.mk_eq ctx a b
  | Pair (a1, a2), Pair (b1, b2) ->
      Z3.Boolean.mk_and ctx [ equal_encoded ctx a1 b1; equal_encoded ctx a2 b2 ]
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "equal_encoded: shape mismatch"

let rec ite_encoded (ctx : Z3.context) (guard : Z3.Expr.expr)
    (a : encoded_value) (b : encoded_value) : encoded_value =
  match (a, b) with
  | Scalar a, Scalar b -> Scalar (Z3.Boolean.mk_ite ctx guard a b)
  | Pair (a1, a2), Pair (b1, b2) ->
      Pair (ite_encoded ctx guard a1 b1, ite_encoded ctx guard a2 b2)
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "ite_encoded: shape mismatch"

let as_scalar (ev : encoded_value) : Z3.Expr.expr =
  match ev with
  | Scalar e -> e
  | Pair _ -> invalid_arg "as_scalar: expected a scalar encoded value"

(** Sort of a scalar (non-pair) basic type. Raises on [TPair]: pairs have no
    single SMT sort any more, see {!encoded_value}. *)
let mk_basic_sort (ctx : Z3.context) (tau : basic_var_type) : Z3.Sort.sort =
  match tau with
  | TBoolean -> Z3.Boolean.mk_sort ctx
  | TInteger -> Z3.Arithmetic.Integer.mk_sort ctx
  | TIntegerBounded _ -> Z3.Arithmetic.Integer.mk_sort ctx
  | TReal -> Z3.Arithmetic.Real.mk_sort ctx
  | TPair _ -> invalid_arg "mk_basic_sort: not a scalar type"

(** The name of component [i] (0 for [fst], 1 for [snd]) of a pair named [name].
    The single source of the naming shared by {!mk_basic_const} and
    {!scalar_leaves_of_identifier}. *)
let component_name (name : string) (i : int) : string =
  name ^ "." ^ Int.to_string i

let rec mk_basic_const (ctx : Z3.context) (tau : basic_var_type) (name : string)
    : encoded_value =
  match tau with
  | TPair (tau1, tau2) ->
      Pair
        ( mk_basic_const ctx tau1 (component_name name 0),
          mk_basic_const ctx tau2 (component_name name 1) )
  | (TBoolean | TInteger | TIntegerBounded _ | TReal) as tau ->
      Scalar (Z3.Expr.mk_const_s ctx name (mk_basic_sort ctx tau))

let rec scalar_leaves_of_identifier (y : annotated_identifier) :
    annotated_identifier list =
  match get_basic_type y.tau.var_type with
  | Some (TPair (tau1, tau2)) ->
      let component i tau =
        {
          y with
          id = component_name y.id i;
          tau = { y.tau with var_type = TBasic tau };
        }
      in
      scalar_leaves_of_identifier (component 0 tau1)
      @ scalar_leaves_of_identifier (component 1 tau2)
  | Some (TBoolean | TInteger | TIntegerBounded _ | TReal) | None -> [ y ]

let mk_var_const (ctx : Z3.context) (v_type : var_type) (name : string) :
    encoded_value option =
  match v_type with
  | TDistribution _ -> None
  | TBasic tau -> Some (mk_basic_const ctx tau name)

let rec encode_program_value (ctx : Z3.context) (v : value) : encoded_value =
  match v with
  | BooleanV b -> Scalar (Z3.Boolean.mk_val ctx b)
  | IntegerV n -> Scalar (Z3.Arithmetic.Integer.mk_numeral_i ctx n)
  | RealV x -> Scalar (mk_real_of_float ctx x)
  | PairV (v1, v2) ->
      Pair (encode_program_value ctx v1, encode_program_value ctx v2)

(** Returns a list of accessors to variables. Return an association identifier
    -> encoded value and a list of the scalar SMT terms that make up the program
    state. [prefix] is added to program variables. *)
let make_vars_accessors ~(prefix : string) (ctx : Z3.context)
    (vars : variables_environment) : accessors_association * Z3.Expr.expr list =
  let vars_with_const =
    List.filter_map vars ~f:(fun (v, t) ->
        get_basic_type t.var_type
        |> Option.map ~f:(fun tau_out ->
            let is_program_var = is_program_vartype t in
            let var_name = if is_program_var then prefix ^ v else v in
            let var_const = mk_basic_const ctx tau_out var_name in
            (v, (var_const, is_program_var))))
  in
  let association =
    Hashtbl.of_alist_exn ~growth_allowed:false
      ~size:(List.length vars_with_const)
      (module String)
      vars_with_const
    |> Hashtbl.map ~f:(fun (var_const, _) -> var_const)
  in
  ( association,
    List.concat_map vars_with_const ~f:(fun (_, (ev, is_program_var)) ->
        if is_program_var then leaves ev else []) )

(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
let update_st_vars_accessors (vars : variables_environment)
    (accessors : accessors_association)
    (accessors_st_vars : accessors_association) : accessors_association =
  Hashtbl.mapi accessors ~f:(fun ~key ~data ->
      (* if key is a program variable *)
      if is_program_variable vars key
      (* Use the existential accessor *)
      then Hashtbl.find_exn accessors_st_vars key
      (* Else forward the previous accessor *)
        else data)
