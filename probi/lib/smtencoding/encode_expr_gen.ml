(** Encoding of {!Ir.Expr_gen} expressions in the SMT, parameterized over the
    distribution slot.

    This exists for the same reason {!Ir.Expr_gen} does, and it breaks the same
    cycle one level up: {!Encode_expr} needs {!Encode_distributions} (to encode
    [DistributionEq] and [ProbOf]), while {!Encode_distributions} needs to
    encode the body of a [Bind]. Since a body is a {!Ir.Expr_gen.pure_expr} --
    provably free of distributions -- it can be encoded by this module, which
    depends on neither. *)

open Ir.Types
open Ir.Program_states
open Ir.Expr_gen
open Encode_program_states
open Base

type 'd encode_d_ops = {
  encode_d_eq : 'd -> 'd -> Z3.Expr.expr;
  encode_d_prob : 'd -> value -> Z3.Expr.expr;
}
(** How to encode the two expression forms that mention a distribution. *)

(** Returns an encoded value for the expression evaluated on state st.
    Identifiers are resolved using a function. *)
let encode_typed_expr (ctx : Z3.context) (ops : 'd encode_d_ops)
    (resolve_id : annotated_identifier -> encoded_value) =
  let rec go (a : 'd typed_expr) : encoded_value =
    match a.expr with
    | Id x -> resolve_id x
    | ValI v -> Scalar (Z3.Arithmetic.Integer.mk_numeral_i ctx v)
    | ValB b -> Scalar (Z3.Boolean.mk_val ctx b)
    | ValR v -> Scalar (Z3.Arithmetic.Real.mk_numeral_s ctx (Float.to_string v))
    | Unop (op, a1) -> (
        match (op, go a1) with
        | First, Pair (v1, _) -> v1
        | Second, Pair (_, v2) -> v2
        | Not, Scalar e -> Scalar (Z3.Boolean.mk_not ctx e)
        | (First | Second | Not), (Scalar _ | Pair _) ->
            raise (Invalid_argument "Invalid type of operands"))
    | Binop (Comma, a1, a2) -> Pair (go a1, go a2)
    | Binop (Equal, a1, a2) -> Scalar (equal_encoded ctx (go a1) (go a2))
    | Binop (NotEqual, a1, a2) ->
        Scalar (Z3.Boolean.mk_not ctx (equal_encoded ctx (go a1) (go a2)))
    | Binop (op, a1, a2) ->
        let e1 = as_scalar (go a1) in
        let e2 = as_scalar (go a2) in
        Scalar
          (match (op, a1.tau) with
          | Plus, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_add ctx [ e1; e2 ]
          | Minus, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_sub ctx [ e1; e2 ]
          | Times, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_mul ctx [ e1; e2 ]
          | And, TBoolean -> Z3.Boolean.mk_and ctx [ e1; e2 ]
          | Or, TBoolean -> Z3.Boolean.mk_or ctx [ e1; e2 ]
          | Xor, TBoolean -> Z3.Boolean.mk_xor ctx e1 e2
          | Mod, (TInteger | TIntegerBounded _) ->
              Z3.Arithmetic.Integer.mk_mod ctx e1 e2
          | LessOrEqual, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_le ctx e1 e2
          | LessThan, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_lt ctx e1 e2
          | GreaterOrEqual, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_ge ctx e1 e2
          | GreaterThan, (TInteger | TIntegerBounded _ | TReal) ->
              Z3.Arithmetic.mk_gt ctx e1 e2
          | ( ( Plus | Minus | Times | And | Or | Xor | Mod | LessOrEqual
              | LessThan | GreaterOrEqual | GreaterThan ),
              _ )
          | (Comma | Equal | NotEqual), _ ->
              raise (Invalid_argument "Invalid type of operands"))
    | TernaryOp (ag, a1, a2) ->
        let eg = as_scalar (go ag) in
        ite_encoded ctx eg (go a1) (go a2)
    | DistributionEq (mu1, mu2) -> Scalar (ops.encode_d_eq mu1 mu2)
    | ProbOf (mu, v) -> Scalar (ops.encode_d_prob mu v)
  in
  go

(** {!encode_d_ops} at {!Ir.Expr_gen.nothing}: unreachable, since a [pure_expr]
    has no [DistributionEq] and no [ProbOf]. *)
let pure_encode_ops : nothing encode_d_ops =
  let absurd : type a. nothing -> a = function _ -> . in
  { encode_d_eq = (fun n _ -> absurd n); encode_d_prob = (fun n _ -> absurd n) }

(** Encodes a [pure_expr], resolving every free variable to a constant named
    after it.

    That naming is the same one [Encode_program_states.make_vars_accessors]
    gives non-program variables (and the one [Invert_functions.mk_func_of_expr]
    relies on), so a quantified variable encoded here denotes the same SMT
    constant as everywhere else. It would be wrong for a *program* variable,
    which gets a prefix -- which is one reason [Ir.Distribution.mk_bind] refuses
    a body that mentions one. *)
let encode_pure_expr (ctx : Z3.context) (e : pure_expr) : encoded_value =
  encode_typed_expr ctx pure_encode_ops
    (fun x ->
      mk_var_const ctx x.tau.var_type x.id
      |> Option.value_exn
           ~message:"a pure_expr variable is never a distribution")
    e
