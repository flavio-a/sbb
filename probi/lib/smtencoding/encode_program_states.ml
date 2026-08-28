(* Description and utilities of SMT-solver states. *)

open Smt_utils
open Ir.Types
open Ir.Program_states
open Base

(** A probi value encoded for the SMT solver. Mirrors [basic_var_type]'s shape:
    either a single SMT term, or a pair of two (recursively) encoded values.
    smtml has no compound/datatype sort usable against the Z3 backend, so a
    [TPair] can't be a single fused SMT term the way it was under [Z3.Datatype].
*)
type encoded_value =
  | Scalar of Smtml.Expr.t
  | Pair of encoded_value * encoded_value

type accessors_association = (identifier, encoded_value) Hashtbl.t

let rec leaves (ev : encoded_value) : Smtml.Expr.t list =
  match ev with Scalar e -> [ e ] | Pair (a, b) -> leaves a @ leaves b

let expect_scalar (ev : encoded_value) : Smtml.Expr.t =
  match ev with
  | Scalar e -> e
  | Pair _ -> invalid_arg "expect_scalar: expected a scalar encoded value"

let rec equal_encoded (a : encoded_value) (b : encoded_value) : Smtml.Expr.t =
  match (a, b) with
  | Scalar a, Scalar b -> Smtml.Expr.Bool.equal a b
  | Pair (a1, a2), Pair (b1, b2) ->
      Smtml.Expr.Bool.and_ (equal_encoded a1 b1) (equal_encoded a2 b2)
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "equal_encoded: shape mismatch"

let rec ite_encoded (guard : Smtml.Expr.t) (a : encoded_value)
    (b : encoded_value) : encoded_value =
  match (a, b) with
  | Scalar a, Scalar b -> Scalar (Smtml.Expr.Bool.ite guard a b)
  | Pair (a1, a2), Pair (b1, b2) ->
      Pair (ite_encoded guard a1 a2, ite_encoded guard b1 b2)
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "ite_encoded: shape mismatch"

let smt_ty_of_basic (tau : basic_var_type) : Smtml.Ty.t =
  match tau with
  | TBoolean -> Smtml.Ty.Ty_bool
  | TInteger | TIntegerBounded _ -> Smtml.Ty.Ty_int
  | TReal -> Smtml.Ty.Ty_real
  | TPair _ -> invalid_arg "smt_ty_of_basic: TPair has no single SMT sort"

let rec mk_basic_const (tau : basic_var_type) (name : string) : encoded_value =
  match tau with
  | TBoolean ->
      Scalar (Smtml.Expr.symbol (Smtml.Symbol.make_const Smtml.Ty.Ty_bool name))
  | TInteger | TIntegerBounded _ ->
      Scalar (Smtml.Expr.symbol (Smtml.Symbol.make_const Smtml.Ty.Ty_int name))
  | TReal ->
      Scalar (Smtml.Expr.symbol (Smtml.Symbol.make_const Smtml.Ty.Ty_real name))
  | TPair (tau1, tau2) ->
      Pair (mk_basic_const tau1 (name ^ ".0"), mk_basic_const tau2 (name ^ ".1"))

let mk_var_const (v_type : var_type) (name : string) : encoded_value option =
  match v_type with
  | TDistribution _ -> None
  | TBasic tau -> Some (mk_basic_const tau name)

let rec encode_program_value (v : value) : encoded_value =
  match v with
  | BooleanV b -> Scalar (Smtml.Expr.Bool.v b)
  | IntegerV n -> Scalar (Smtml.Expr.value (Smtml.Value.Int (Z.of_int n)))
  | RealV x -> Scalar (mk_real_of_float x)
  | PairV (v1, v2) -> Pair (encode_program_value v1, encode_program_value v2)

(** Returns a list of accessors to variables. Return an association identifier
    -> encoded value and a list of the scalar SMT terms that make up the program
    state. [prefix] is added to program variables. *)
let make_vars_accessors ~(prefix : string) (vars : variables_environment) :
    accessors_association * Smtml.Expr.t list =
  let vars_with_const =
    List.filter_map vars ~f:(fun (v, t) ->
        get_basic_type t.var_type
        |> Option.map ~f:(fun tau_out ->
            let is_program_var = is_program_variable_type t in
            let var_name = if is_program_var then prefix ^ v else v in
            let var_const = mk_basic_const tau_out var_name in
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
