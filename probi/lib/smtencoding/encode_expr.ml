(** Utils to encode an Assertions.Syntax.aexpr in the SMT *)

open Ir.Types
open Ir.Expr
open Smt_utils
open Encode_program_states
open Encode_distributions
open Base

(** Returns the encoded value of the aexpr evaluated on state st. Identifiers
    are resolved using a function.

    Equality/inequality is defined structurally on [encoded_value] (via
    {!equal_encoded}) since a pair-typed operand is no longer a single SMT term;
    every other operator requires both operands to already be [Scalar]
    (guaranteed by typechecking upstream). *)
let encode_typed_expr (resolve_id : annotated_identifier -> encoded_value) =
  let rec go (a : typed_expr) : encoded_value =
    match a.expr with
    | Id x -> resolve_id x
    | ValI v -> Scalar (Smtml.Expr.value (Smtml.Value.Int (Z.of_int v)))
    | ValB b -> Scalar (Smtml.Expr.Bool.v b)
    | ValR v -> Scalar (mk_real_of_float v)
    | Unop (op, a) -> (
        match (op, go a) with
        | First, Pair (v1, _) -> v1
        | Second, Pair (_, v2) -> v2
        | Not, Scalar e -> Scalar (Smtml.Expr.Bool.not e)
        | (First | Second), Scalar _ | Not, Pair _ ->
            raise (Invalid_argument "Invalid type of operands"))
    | Binop (Comma, a1, a2) ->
        (* Comma is treated separately because it can work on operands of
           different (possibly pair) types: it's just tree construction, no
           SMT-level encoding needed. *)
        Pair (go a1, go a2)
    | Binop (op, a1, a2)
      when equal_expr_bin_op op Equal || equal_expr_bin_op op NotEqual ->
        (* Equality must recurse structurally: either operand may be a
           [Pair], which is no longer a single fused SMT term to compare
           with a plain [Expr.Bool.equal]. *)
        let eq = equal_encoded (go a1) (go a2) in
        Scalar
          (if equal_expr_bin_op op Equal then eq else Smtml.Expr.Bool.not eq)
    | Binop (op, a1, a2) -> (
        match (go a1, go a2) with
        | Scalar e1, Scalar e2 -> (
            (* Dispatch on the IR's own static type of the first operand,
               not [Smtml.Expr.ty e1]: for a [Relop] node, [Expr.ty] returns
               the *operand* type (eg. [Ty_real] for comparing two reals),
               not [Ty_bool] -- so it misreports the type of an operand that
               is itself the result of a nested comparison (eg.
               [(p <= 0) && (p <= 1)]), sending it into the catch-all below
               instead of the [And]/[Ty_bool] case. *)
            let ty = smt_ty_of_basic a1.tau in
            match (op, ty) with
            | Plus, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.binop ty Smtml.Ty.Binop.Add e1 e2)
            | Minus, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.binop ty Smtml.Ty.Binop.Sub e1 e2)
            | Times, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.binop ty Smtml.Ty.Binop.Mul e1 e2)
            | And, Smtml.Ty.Ty_bool -> Scalar (Smtml.Expr.Bool.and_ e1 e2)
            | Or, Smtml.Ty.Ty_bool -> Scalar (Smtml.Expr.Bool.or_ e1 e2)
            | Xor, Smtml.Ty.Ty_bool ->
                Scalar (Smtml.Expr.binop ty Smtml.Ty.Binop.Xor e1 e2)
            | Mod, Smtml.Ty.Ty_int ->
                (* Euclidean remainder, matching [Ir.Expr]'s own reference
                   semantics for [%] ([Base.Int.( % )]) -- smtml has no
                   [Binop] reaching Z3's Euclidean [mk_mod] directly, so this
                   is synthesized from the truncating [Rem] primitive (see
                   [Smt_utils.mk_euclid_mod]). Consistency with the reference
                   semantics matters beyond just this expression's own value:
                   [Invert_functions] re-encodes arbitrary source expressions
                   through this same function to build its candidate inverse
                   [f], and its wraparound correction is inherently Euclidean
                   ([TIntegerBounded n]'s domain is [\[0, n)]) -- a truncating
                   [Mod] here would silently break that round-trip whenever an
                   unbounded parameter inside the modulus goes negative. *)
                Scalar (mk_euclid_mod e1 e2)
            | LessOrEqual, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.relop ty Smtml.Ty.Relop.Le e1 e2)
            | LessThan, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.relop ty Smtml.Ty.Relop.Lt e1 e2)
            | GreaterOrEqual, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                (* [Ty.Relop] has no [Ge]/[Gt]: flip the operands onto
                   [Le]/[Lt] instead. *)
                Scalar (Smtml.Expr.relop ty Smtml.Ty.Relop.Le e2 e1)
            | GreaterThan, (Smtml.Ty.Ty_int | Smtml.Ty.Ty_real) ->
                Scalar (Smtml.Expr.relop ty Smtml.Ty.Relop.Lt e2 e1)
            | _ -> raise (Invalid_argument "Invalid type of operands"))
        | (Pair _, _ | _, Pair _) as _mismatch ->
            raise (Invalid_argument "Should not happen if typechecks"))
    | TernaryOp (ag, a1, a2) -> (
        match go ag with
        | Scalar guard -> ite_encoded guard (go a1) (go a2)
        | Pair _ -> raise (Invalid_argument "Should not happen if typechecks"))
    | DistributionEq (mu1, mu2) -> Scalar (encode_distributions_eq mu1 mu2)
    | ProbOf (mu, v) -> Scalar (probability_of_outcome mu v)
  in
  go

(** Returns the encoded value of the aexpr evaluated on state st (with given
    accessors) *)
let encode_typed_expr_accessors (accessors : accessors_association)
    (a : typed_expr) : encoded_value =
  let resolver x = Base.Hashtbl.find_exn accessors x.id in
  encode_typed_expr resolver a
