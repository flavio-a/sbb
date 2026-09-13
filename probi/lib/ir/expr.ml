(** Internal representation (IR) for expressions.

    This is {!Expr_gen} instantiated at [Distribution.distribution]: the types
    are re-exported (so [open Ir.Expr] still brings the constructors into
    scope), and every traversal that needs to look inside a distribution is
    {!Expr_gen}'s generic one partially applied to {!distr_ops}.

    The other instantiation, at the empty type, lives in {!Distribution} and is
    what the body of a [Distribution.Bind] is made of. *)

open Types
open Program_states
open Distribution
open Base
open Base.Set
open Base.Or_error.Let_syntax

(* Re-export of the parameterized types. The [type t = M.t = | ...] form keeps
   the type equality with Expr_gen while making the constructors available
   here, so [open Ir.Expr] behaves exactly as it did before. It has to happen
   at full arity -- an instantiated parameterized type cannot be re-exported
   with its constructors -- hence the [gen_] aliases, immediately specialized
   below to the monomorphic [expr]/[typed_expr] everything else refers to. *)

type expr_un_op = Expr_gen.expr_un_op = Not | First | Second

type expr_bin_op = Expr_gen.expr_bin_op =
  | Plus
  | Minus
  | Times
  | And
  | Or
  | Xor
  | Mod
  | Equal
  | NotEqual
  | LessOrEqual
  | LessThan
  | GreaterOrEqual
  | GreaterThan
  | Comma

type 'd gen_expr = 'd Expr_gen.expr =
  | Id of annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * 'd gen_typed_expr
  | Binop of expr_bin_op * 'd gen_typed_expr * 'd gen_typed_expr
  | TernaryOp of 'd gen_typed_expr * 'd gen_typed_expr * 'd gen_typed_expr
  | DistributionEq of 'd * 'd
  | ProbOf of 'd * value

and 'd gen_typed_expr = 'd Expr_gen.typed_expr = {
  expr : 'd gen_expr;
  tau : basic_var_type;
}

type expr = distribution gen_expr
type typed_expr = distribution gen_typed_expr

let equal_expr_un_op = Expr_gen.equal_expr_un_op
let pp_expr_un_op = Expr_gen.pp_expr_un_op
let show_expr_un_op = Expr_gen.show_expr_un_op
let equal_expr_bin_op = Expr_gen.equal_expr_bin_op
let pp_expr_bin_op = Expr_gen.pp_expr_bin_op
let show_expr_bin_op = Expr_gen.show_expr_bin_op
let equal_expr = Expr_gen.equal_expr equal_distribution
let pp_expr fmt e = Expr_gen.pp_expr pp_distribution fmt e
let show_expr e = Expr_gen.show_expr pp_distribution e
let equal_typed_expr = Expr_gen.equal_typed_expr equal_distribution
let pp_typed_expr fmt e = Expr_gen.pp_typed_expr pp_distribution fmt e
let show_typed_expr e = Expr_gen.show_typed_expr pp_distribution e

(** How to look inside the distribution slot. Built once, and partially applied
    into every generic traversal below. *)
let distr_ops : distribution Expr_gen.d_ops =
  {
    fv_d = fv_distribution;
    fv_annotated_d = fv_annotated_distribution;
    equal_d = equal_distribution;
    (* Same ordering rule as for expression equalities: put the definiendum
       first, and break ties between two distribution variables with
       le_identifiers_kind. *)
    normalize_d_eq =
      (fun mu1 mu2 ->
        match (is_distribution_id mu1, is_distribution_id mu2) with
        | None, None -> (mu1, mu2)
        | Some _, None -> (mu1, mu2)
        | None, Some _ -> (mu2, mu1)
        | Some x1, Some x2 ->
            if Expr_gen.le_identifiers_kind x1 x2 then (mu1, mu2) else (mu2, mu1));
    rename_var_d = rename_var_distribution;
    alpha_rename_d = alpha_rename_distribution;
    replace_var_d = replace_var_distribution;
    replace_distr_d = replace_distr_distribution;
  }

(* Traversals that never look inside a distribution: taken as they are. *)

let are_same_type = Expr_gen.are_same_type
let get_unop_result_type = Expr_gen.get_unop_result_type
let get_binop_result_type = Expr_gen.get_binop_result_type
let is_id = Expr_gen.is_id
let is_valb = Expr_gen.is_valb
let is_equality = Expr_gen.is_equality
let is_distribution_eq = Expr_gen.is_distribution_eq
let split_and = Expr_gen.split_and
let le_identifiers_kind = Expr_gen.le_identifiers_kind
let typed_expr_of_value = Expr_gen.typed_expr_of_value
let recompute_types = Expr_gen.recompute_types
let value_of_typed_expr = Expr_gen.value_of_typed_expr

(* Traversals that do: specialized at distr_ops. *)

let normalize_equalities = Expr_gen.normalize_equalities distr_ops
let simplify_expr = Expr_gen.simplify_expr distr_ops
let fv_expr = Expr_gen.fv_expr distr_ops
let fv_annotated_expr = Expr_gen.fv_annotated_expr distr_ops
let rename_var_expr = Expr_gen.rename_var_expr distr_ops
let alpha_rename_expr = Expr_gen.alpha_rename_expr distr_ops
let replace_var_expr = Expr_gen.replace_var_expr distr_ops
let subst_var_expr = Expr_gen.subst_var_expr distr_ops
let replace_distr_expr = Expr_gen.replace_distr_expr distr_ops
let replace_subexpression = Expr_gen.replace_subexpression distr_ops
let replace_subexpressions = Expr_gen.replace_subexpressions distr_ops
let are_expr_equal = Expr_gen.are_expr_equal distr_ops

(* ========================================================================== *)
(* Conversions to and from the [nothing] instantiation. *)

(** See the [.mli] for the contract. *)
let rec pure_of_typed_expr (e : typed_expr) : Expr_gen.pure_expr option =
  let open Option.Let_syntax in
  let warp expr = { expr; tau = e.tau } in
  match e.expr with
  | Id x -> Some (warp (Id x))
  | ValI n -> Some (warp (ValI n))
  | ValB b -> Some (warp (ValB b))
  | ValR r -> Some (warp (ValR r))
  | Unop (op, e1) ->
      let%map e1 = pure_of_typed_expr e1 in
      warp (Unop (op, e1))
  | Binop (op, e1, e2) ->
      let%bind e1 = pure_of_typed_expr e1 in
      let%map e2 = pure_of_typed_expr e2 in
      warp (Binop (op, e1, e2))
  | TernaryOp (eg, e1, e2) ->
      let%bind eg = pure_of_typed_expr eg in
      let%bind e1 = pure_of_typed_expr e1 in
      let%map e2 = pure_of_typed_expr e2 in
      warp (TernaryOp (eg, e1, e2))
  (* The two constructors that hold a distribution: this is exactly what makes
     the conversion partial. *)
  | DistributionEq (_, _) | ProbOf (_, _) -> None

(** See the [.mli] for the contract. *)
let rec typed_expr_of_pure (e : Expr_gen.pure_expr) : typed_expr =
  let warp expr = { expr; tau = e.tau } in
  match e.expr with
  | Id x -> warp (Id x)
  | ValI n -> warp (ValI n)
  | ValB b -> warp (ValB b)
  | ValR r -> warp (ValR r)
  | Unop (op, e1) -> warp (Unop (op, typed_expr_of_pure e1))
  | Binop (op, e1, e2) ->
      warp (Binop (op, typed_expr_of_pure e1, typed_expr_of_pure e2))
  | TernaryOp (eg, e1, e2) ->
      warp
        (TernaryOp
           (typed_expr_of_pure eg, typed_expr_of_pure e1, typed_expr_of_pure e2))
  (* [Expr_gen.nothing] is empty, so these two branches cannot happen. Refuting
     them is how we say "a pure_expr provably holds no distribution" -- no
     failwith, no Option. *)
  | DistributionEq (_, _) | ProbOf (_, _) -> .

(** Substitution of variable with an expression in distributions. *)
let subst_var_distribution (x : annotated_identifier) (subst : typed_expr)
    (mu : distribution) : distribution Or_error.t =
  let fvs = fv_distribution mu in
  if mem fvs x.id then
    let%bind v =
      value_of_typed_expr subst
      |> Result.of_option
           ~error:
             (Error.createf
                "can't replace variable %s with expression because it appears \
                 in a distribution"
                x.id)
    in
    replace_var_distribution x v mu
  else return mu
