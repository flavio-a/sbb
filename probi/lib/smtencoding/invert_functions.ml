(** Utilities to prove that a function is invertible *)

open Ir.Types
open Ir.Expr
open Encode_program_states
open Encode_expr
open Smt_utils
open Quantifiers_utils
open Base

(** Extracts the underlying SMT term of an [encoded_value] known to be scalar.
    Pair types are not supported by any of the invertibility machinery below
    (mirrors [mk_constraint_of_type], which always failed on [TPair] even before
    this port). *)
let expect_scalar (ev : encoded_value) : Smtml.Expr.t =
  match ev with
  | Scalar e -> e
  | Pair _ -> failwith "Pair types in invertible matches not supported"

(** Returns a function computing [e] with [x]'s free occurrence bound to the
    given value and every other free identifier resolved to its normal const.

    Replaces the old [f] + [Expr.substitute_one x_const v] pattern: smtml has no
    [Expr.substitute], so instead of substituting into one pre-built term, [e]
    is re-encoded from scratch on every call via a resolver that special-cases
    [x]. *)
let mk_func_of_expr (e : typed_expr) (x : annotated_identifier) :
    Smtml.Expr.t -> Smtml.Expr.t =
 fun (v : Smtml.Expr.t) ->
  let resolve_id (y : annotated_identifier) : encoded_value =
    if String.equal y.id x.id then Scalar v
    else mk_var_const y.tau.var_type y.id |> Option.value_exn
  in
  encode_typed_expr resolve_id e |> expect_scalar

(** Given an annotated identifier, returns its SMT const as well as some
    constraint to force the value in the domain. *)
let mk_constraint_of_type (y : annotated_identifier) :
    Smtml.Expr.t * Smtml.Expr.t =
  let tau_y = y.tau.var_type |> get_basic_type |> Option.value_exn in
  let expr_y = mk_basic_const tau_y y.id |> expect_scalar in
  match tau_y with
  | TBoolean -> (expr_y, Smtml.Expr.Bool.true_)
  | TIntegerBounded n ->
      let expr_0 = Smtml.Expr.value (Smtml.Value.Int Z.zero) in
      let expr_n = Smtml.Expr.value (Smtml.Value.Int (Z.of_int n)) in
      ( expr_y,
        Smtml.Expr.Bool.and_
          (Smtml.Expr.relop Smtml.Ty.Ty_int Smtml.Ty.Relop.Le expr_0 expr_y)
          (Smtml.Expr.relop Smtml.Ty.Ty_int Smtml.Ty.Relop.Lt expr_y expr_n) )
  | TInteger -> (expr_y, Smtml.Expr.Bool.true_)
  | TReal -> (expr_y, Smtml.Expr.Bool.true_)
  | TPair _ -> failwith "Pair types in invertible matches not supported"

(** [(a mod_e n)] for a literal modulus [n]: thin wrapper around
    [Smt_utils.mk_euclid_mod] (shared with [Encode_expr]'s [Mod] case, which
    needs the same Euclidean semantics for a different reason -- see there).
    Needed here specifically because [define_f_linear]'s candidate inverse must
    land back in [\[0, n)] to match [TIntegerBounded n]'s invariant. *)
let mk_euclid_mod (e : Smtml.Expr.t) (n : int) : Smtml.Expr.t =
  mk_euclid_mod e (Smtml.Expr.value (Smtml.Value.Int (Z.of_int n)))

(** Declares a function f that is equal to a linear function for each assignment
    of boolean parameters. Coefficients are created once from [params] and
    captured in the returned closure, so repeated calls to the closure share the
    same coefficients. The optional parameter [p] is a modulus that can be
    applied to the linear function. *)
let define_f_linear ?(p : int option = None)
    (params : annotated_identifier list) (x : annotated_identifier) :
    Smtml.Expr.t list -> Smtml.Expr.t =
  (* Only the Int-typed params determine the shape of the coefficients
     ([a_i] per Int param, plus one constant [b]): unlike the old
     [Z3.FuncDecl.mk_fresh_func_decl], smtml's [Expr.app] infers a symbol's
     call-site domain from the actual argument expressions rather than
     needing it declared up front, so the Boolean params don't need to be
     collected here at all. *)
  let is_bool_param (y : annotated_identifier) : bool =
    get_basic_type y.tau.var_type
    |> Option.value_exn
    |> equal_basic_var_type TBoolean
  in
  let all_params = x :: params in
  let params_int = List.filter all_params ~f:(Fn.non is_bool_param) in
  let mk_coefficient prefix = fresh_symbol Smtml.Ty.Ty_int prefix in
  let b_decl = mk_coefficient "b" in
  let a_decls = List.map params_int ~f:(fun _ -> mk_coefficient "a") in
  fun (actual_params : Smtml.Expr.t list) ->
    (* [actual_params] is always positionally parallel to [all_params] (both
       callers -- [f_inv_x] here and [mk_f_inv_constr] -- build it as one
       value per entry of [x :: params], in that order), so which slot is
       Boolean-vs-Int is read off [all_params]'s own static types, not
       [Smtml.Expr.ty] on the actual term: a param's actual value here can
       itself be a compound Int-valued term built from [Bool.ite] (eg. when
       [f_x]/[f_inv_x] are composed with each other during the round-trip
       checks below), and [Expr.ty] on a [Bool.ite] node returns [Ty_bool]
       unconditionally (its *condition*'s type, not the branch/value type it
       actually evaluates to) -- the same misreporting-on-compound-nodes
       pattern as [Relop] (see [Encode_program_states.smt_ty_of_basic]'s
       docstring), just a different node kind tripping over it here. *)
    let actual_params_bool, actual_params_int =
      List.zip_exn all_params actual_params
      |> List.partition_tf ~f:(fun (y, _) -> is_bool_param y)
      |> fun (bs, is) -> (List.map bs ~f:snd, List.map is ~f:snd)
    in
    let apply_to_bool sym = Smtml.Expr.app sym actual_params_bool in
    let b = apply_to_bool b_decl in
    let a_time_x_s =
      List.map2_exn a_decls actual_params_int ~f:(fun a_decl x ->
          let a = apply_to_bool a_decl in
          Smtml.Expr.binop Smtml.Ty.Ty_int Smtml.Ty.Binop.Mul a x)
    in
    let f_linear =
      List.fold a_time_x_s ~init:b ~f:(fun acc e ->
          Smtml.Expr.binop Smtml.Ty.Ty_int Smtml.Ty.Binop.Add acc e)
    in
    match p with None -> f_linear | Some n -> mk_euclid_mod f_linear n

let declare_f_inv (params : annotated_identifier list)
    (x : annotated_identifier) : Smtml.Expr.t list -> Smtml.Expr.t =
  match x.tau.var_type |> get_basic_type |> Option.value_exn with
  | TReal ->
      (* This will probably just always fail *)
      Smtml.Expr.app (fresh_symbol Smtml.Ty.Ty_real "f-inv")
  | TBoolean ->
      (* The SMT solver is smart enough to figure out a boolean inverse *)
      Smtml.Expr.app (fresh_symbol Smtml.Ty.Ty_bool "f-inv")
  | TPair _ ->
      (* Never actually reachable: [mk_constraint_of_type] always fails first
         on any Pair-typed variable in [x :: params], the same as before this
         port (the old Z3-datatype-based [get_variable_sort] could build a
         fused pair sort here, but [mk_f_inv_constr] always crashed
         downstream via [mk_constraint_of_type] regardless). Fails explicitly
         here instead of relying on that downstream crash, since smtml has no
         compound sort to give [f-inv] a return type with in the first
         place. *)
      failwith "Pair types in invertible matches not supported"
  | TIntegerBounded n -> define_f_linear ~p:(Some n) params x
  | TInteger -> define_f_linear ~p:None params x

(** Given [(vq@2 + r1{1}) % 32] and [r1 : Bool], declares a function [f-inv] and
    gives a constraint such that [f-inv] is the inverse in x of [f].*)
let mk_f_inv_constr (e : typed_expr) (params : annotated_identifier list)
    (x : annotated_identifier) :
    (Smtml.Expr.t list -> Smtml.Expr.t) * Smtml.Expr.t =
  let f_x = mk_func_of_expr e x in
  let f_inv = declare_f_inv params x in
  let expr_x =
    mk_basic_const (x.tau.var_type |> get_basic_type |> Option.value_exn) x.id
    |> expect_scalar
  in
  let all_vars_constrs = x :: params |> List.map ~f:mk_constraint_of_type in
  let f_inv_x (v : Smtml.Expr.t) : Smtml.Expr.t =
    f_inv (v :: (List.tl_exn all_vars_constrs |> List.map ~f:fst))
  in
  let f_f_inv = Smtml.Expr.Bool.equal expr_x (f_x (f_inv_x expr_x)) in
  let f_inv_f = Smtml.Expr.Bool.equal expr_x (f_inv_x (f_x expr_x)) in
  let impl =
    Smtml.Expr.Bool.implies
      (mk_and_all (List.map all_vars_constrs ~f:snd))
      (Smtml.Expr.Bool.and_ f_f_inv f_inv_f)
    |> smt_simplify_finv_expr
  in
  (f_inv, mk_forall_expr (List.map all_vars_constrs ~f:fst) impl)

(** Performs the invertibility check. y_vec are the free variables of e *)
let is_invertible (e : typed_expr) (y_vec : annotated_identifier list)
    (x : annotated_identifier) : bool =
  let params =
    Smtml.Params.(
      default () $ (Timeout, (Local_config.get ()).invert_functions_timeout))
  in
  let solver = Z3Batch.create ~params () in
  let _f_inv, is_inv = mk_f_inv_constr e y_vec x in
  Z3Batch.add solver [ is_inv ];
  (* Stdlib.print_endline (Smtml.Expr.to_string is_inv); *)
  match Z3Batch.check solver [] with
  | `Unsat | `Unknown -> false
  | `Sat -> true
