(** Utils to encode an Assertions.Syntax.aexpr in the SMT *)

open Ir.Types
open Ir.Expr
open Encode_program_states
open Encode_distributions
open Base

(** Returns an encoded value for the aexpr evaluated on state st. Identifiers
    are resolved using a function. *)
let encode_typed_expr (ctx : Z3.context)
    (resolve_id : annotated_identifier -> encoded_value) =
  let rec go (a : typed_expr) : encoded_value =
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
    | DistributionEq (mu1, mu2) -> Scalar (encode_distributions_eq ctx mu1 mu2)
    | ProbOf (mu, v) -> Scalar (probability_of_outcome ctx mu v)
  in
  go

(** Returns an encoded value for the aexpr evaluated on state st (with given
    accessors) *)
let encode_typed_expr_accessors (ctx : Z3.context)
    (accessors : accessors_association) (a : typed_expr) : encoded_value =
  let resolver x = Base.Hashtbl.find_exn accessors x.id in
  encode_typed_expr ctx resolver a
