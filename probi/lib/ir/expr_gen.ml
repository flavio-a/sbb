(** Internal representation (IR) for expressions, parameterized over whatever
    fills the "distribution" slot. The types themselves are defined in
    {!Expr_types} and re-exported here; this module holds the traversals.

    Expressions are internally annotated with types and some other useful
    information.

    The parameter ['d] exists so that this type can be instantiated twice:
    - at [Distribution.distribution], giving the full [Expr.typed_expr] used
      everywhere in the solver;
    - at the empty type {!nothing}, giving {!pure_expr} -- an expression that
      *provably* mentions no distribution, which is what the body of a
      [Distribution.Bind] is made of.

    That second instantiation is the whole point: it keeps distributions first
    order (a distribution can never contain another distribution through an
    expression) while sharing one copy of the traversals, instead of maintaining
    a duplicated distribution-free expression type.

    Functions that need to look *into* the ['d] slot take a {!d_ops} record
    rather than a pile of labelled arguments; [Expr] and [Distribution] each
    build one and partially apply everything once. *)

open Types
open Program_states
open Freevars
open Base
open Base.Set
open Base.Or_error.Let_syntax

(* The types are defined in [Expr_types] and re-exported here with their
   constructors, in the [type t = M.t = | ...] form (as [Expr] does with this
   module), so that everything downstream keeps writing [Expr_gen.expr] and
   [open Ir.Expr_gen] keeps bringing the constructors into scope. See
   [Expr_types] for why they are split out. *)

type expr_un_op = Expr_types.expr_un_op = Not | First | Second

type expr_bin_op = Expr_types.expr_bin_op =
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

type 'd expr = 'd Expr_types.expr =
  | Id of annotated_identifier
  | ValI of int
  | ValB of bool
  | ValR of float
  | Unop of expr_un_op * 'd typed_expr
  | Binop of expr_bin_op * 'd typed_expr * 'd typed_expr
  | TernaryOp of 'd typed_expr * 'd typed_expr * 'd typed_expr
  | DistributionEq of 'd * 'd
  | ProbOf of 'd * value

and 'd typed_expr = 'd Expr_types.typed_expr = {
  expr : 'd expr;
  tau : basic_var_type;
}

type nothing = Expr_types.nothing = |
type pure_expr = Expr_types.pure_expr

let equal_expr_un_op = Expr_types.equal_expr_un_op
let pp_expr_un_op = Expr_types.pp_expr_un_op
let show_expr_un_op = Expr_types.show_expr_un_op
let equal_expr_bin_op = Expr_types.equal_expr_bin_op
let pp_expr_bin_op = Expr_types.pp_expr_bin_op
let show_expr_bin_op = Expr_types.show_expr_bin_op
let equal_expr = Expr_types.equal_expr
let pp_expr = Expr_types.pp_expr
let show_expr = Expr_types.show_expr
let equal_typed_expr = Expr_types.equal_typed_expr
let pp_typed_expr = Expr_types.pp_typed_expr
let show_typed_expr = Expr_types.show_typed_expr
let equal_nothing = Expr_types.equal_nothing
let pp_nothing = Expr_types.pp_nothing
let show_nothing = Expr_types.show_nothing
let equal_pure_expr = Expr_types.equal_pure_expr
let pp_pure_expr = Expr_types.pp_pure_expr
let show_pure_expr = Expr_types.show_pure_expr

type 'd d_ops = {
  fv_d : 'd -> var_set;
  fv_annotated_d : 'd -> annotated_identifier list;
  equal_d : 'd -> 'd -> bool;
  normalize_d_eq : 'd -> 'd -> 'd * 'd;
      (** Orders the two sides of a [DistributionEq] so the definiendum comes
          first. See {!normalize_equalities}. *)
  rename_var_d : identifier -> annotated_identifier -> 'd -> 'd;
  alpha_rename_d : identifier -> identifier -> 'd -> 'd;
  replace_var_d : annotated_identifier -> value -> 'd -> 'd Or_error.t;
  replace_distr_d : annotated_identifier -> 'd -> 'd -> 'd Or_error.t;
}
(** The operations on the ['d] slot needed by the traversals below. *)

(** {!d_ops} at {!nothing}: every field is unreachable, since no value of type
    [nothing] exists. *)
let pure_ops : nothing d_ops =
  let absurd : type a. nothing -> a = function _ -> . in
  {
    fv_d = absurd;
    fv_annotated_d = absurd;
    equal_d = (fun n _ -> absurd n);
    normalize_d_eq = (fun n _ -> absurd n);
    rename_var_d = (fun _ _ n -> absurd n);
    alpha_rename_d = (fun _ _ n -> absurd n);
    replace_var_d = (fun _ _ n -> absurd n);
    replace_distr_d = (fun _ n _ -> absurd n);
  }

let are_same_type (t1 : basic_var_type) (t2 : basic_var_type) : unit Or_error.t
    =
  if not (is_same_type t1 t2) then
    Or_error.errorf "Sub-expressions have different types (%s and %s)"
      (show_basic_var_type t1) (show_basic_var_type t2)
  else return ()

(** Given an operation and the type of the operand, computes the type of the
    result *)
let get_unop_result_type (op : expr_un_op) (t : basic_var_type) :
    basic_var_type Or_error.t =
  match (op, t) with
  | Not, TBoolean -> return TBoolean
  | First, TPair (tau, _) -> return tau
  | Second, TPair (_, tau) -> return tau
  | _ ->
      Or_error.errorf "Can apply %s to type %s" (show_expr_un_op op)
        (show_basic_var_type t)

(** Given an operation and the types of the two operands, computes the type of
    the result *)
let get_binop_result_type (op : expr_bin_op) (t1 : basic_var_type)
    (t2 : basic_var_type) : basic_var_type Or_error.t =
  let check_binop (allowed_types : basic_var_type list option) (op : string)
      (t1 : basic_var_type) (t2 : basic_var_type) =
    let%bind () = are_same_type t1 t2 in
    match allowed_types with
    | None -> return t1
    | Some a_types ->
        if List.mem ~equal:is_same_type a_types t1 then return t1
        else
          Or_error.errorf "Trying to %s sub-expressions of type %s" op
            (show_basic_var_type t1)
  in
  match op with
  | Plus -> check_binop (Some [ TInteger; TReal ]) "sum" t1 t2
  | Minus -> check_binop (Some [ TInteger; TReal ]) "subtract" t1 t2
  | Times -> check_binop (Some [ TInteger; TReal ]) "multiply" t1 t2
  | Mod -> check_binop (Some [ TInteger ]) "modulus" t1 t2
  | Xor -> check_binop (Some [ TBoolean ]) "xor" t1 t2
  | Or -> check_binop (Some [ TBoolean ]) "or" t1 t2
  | And -> check_binop (Some [ TBoolean ]) "and" t1 t2
  | Equal -> check_binop None "equality" t1 t2 >>| Fn.const TBoolean
  | NotEqual -> check_binop None "inequality" t1 t2 >>| Fn.const TBoolean
  | LessOrEqual | LessThan | GreaterOrEqual | GreaterThan ->
      check_binop (Some [ TInteger; TReal ]) "comparison" t1 t2
      >>| Fn.const TBoolean
  | Comma -> return (TPair (t1, t2))

let is_id (e : 'd typed_expr) : annotated_identifier option =
  match e.expr with Id x -> Some x | _ -> None

let is_valb (e : 'd typed_expr) : bool option =
  match e.expr with ValB b -> Some b | _ -> None

let is_vali (e : 'd typed_expr) : int option =
  match e.expr with ValI n -> Some n | _ -> None

let is_equality (e : 'd typed_expr) : ('d typed_expr * 'd typed_expr) option =
  match e.expr with Binop (Equal, e1, e2) -> Some (e1, e2) | _ -> None

let is_distribution_eq (e : 'd typed_expr) : ('d * 'd) option =
  match e.expr with DistributionEq (mu1, mu2) -> Some (mu1, mu2) | _ -> None

(* Splits an expresison b in a list of exprs that are conjoined in b. *)
let rec split_and (b : 'd typed_expr) : 'd typed_expr list =
  match b.expr with
  | Binop (And, b1, b2) -> List.concat_map ~f:split_and [ b1; b2 ]
  | _ -> [ b ]

(* Given two identifiers, sort them in a way that makes the one on the left be
   defined in terms of the one on the right.

   Existential variables should always be defined in terms of something else,
   then program variables, then conditioning and universal variables. *)
let le_identifiers_kind (x1 : annotated_identifier) (x2 : annotated_identifier)
    : bool =
  let comp = compare_var_qualifier x1.tau.qualifier x2.tau.qualifier in
  if comp > 0 then true
  else if comp = 0 then
    let cmp_id = String.compare x1.id x2.id in
    if Int.equal 0 cmp_id then Option.compare Int.compare x1.idx x2.idx <= 0
    else cmp_id < 0
  else false

let rec typed_expr_of_value (v : value) : 'd typed_expr =
  match v with
  | BooleanV b -> { expr = ValB b; tau = TBoolean }
  | IntegerV n -> { expr = ValI n; tau = TIntegerBounded (BConst (n + 1)) }
  | RealV x -> { expr = ValR x; tau = TReal }
  | PairV (v1, v2) ->
      let v1 = typed_expr_of_value v1 in
      let v2 = typed_expr_of_value v2 in
      { expr = Binop (Comma, v1, v2); tau = TPair (v1.tau, v2.tau) }

(** Puts the two sides of an equality in canonical order.

    An identifier goes first -- that is what makes the result a *definitional*
    equality, which [Replacements.is_def_eq] looks for and [As_rewrite] then
    substitutes -- and two identifiers are ranked by {!le_identifiers_kind}.

    When neither side is an identifier there is no definiendum to pick, but the
    two still have to be ordered, or `E1 = E2` and `E2 = E1` stay distinct
    expressions and nothing recognizes them as the same fact. The solver really
    does produce both: [simplify_expr] splitting a pair equality yields `snd v =
    e`, where an input file is as likely to have written `e = snd v`.

    The order used there is structural comparison. It is arbitrary -- it means
    nothing about the expressions -- but it is total and deterministic, which is
    all canonicalization needs. A derived [compare] would be tidier, but it
    would have to be threaded through {!d_ops} and would need an α-aware
    comparison on [Distribution.Bind] to go with the α-aware equality;
    structural comparison stays consistent with itself and needs neither. *)
let order_sides (b1 : 'd typed_expr) (b2 : 'd typed_expr) :
    'd typed_expr * 'd typed_expr =
  match (is_id b1, is_id b2) with
  | Some x1, Some x2 -> if le_identifiers_kind x1 x2 then (b1, b2) else (b2, b1)
  | Some _, None -> (b1, b2)
  | None, Some _ -> (b2, b1)
  | None, None -> if Base.Poly.compare b1 b2 <= 0 then (b1, b2) else (b2, b1)

(* Goes through an assertion and "normalizes" equalities. Normalized equalities
   have identifiers on the left first, and if both LHS and RHS are identifiers
   they are sorted (lexicografically). When neither side is an identifier they
   are still ordered, arbitrarily but deterministically, so that a fact and its
   mirror image normalize to the same expression -- see [order_sides]. *)
let rec normalize_equalities (ops : 'd d_ops) (b : 'd typed_expr) :
    'd typed_expr =
  let wrap_in_b expr = { expr; tau = b.tau } in
  let go = normalize_equalities ops in
  match b.expr with
  | Binop (Equal, b1, b2) ->
      let b1 = go b1 in
      let b2 = go b2 in
      order_sides b1 b2 |> fun (b1, b2) -> Binop (Equal, b1, b2) |> wrap_in_b
  | Id _ | ValI _ | ValB _ | ValR _ -> b
  | Unop (op, b') -> Unop (op, go b') |> wrap_in_b
  | Binop (op, b1, b2) -> Binop (op, go b1, go b2) |> wrap_in_b
  | TernaryOp (bg, b1, b2) -> TernaryOp (go bg, go b1, go b2) |> wrap_in_b
  | DistributionEq (mu1, mu2) ->
      ops.normalize_d_eq mu1 mu2 |> fun (mu1, mu2) ->
      DistributionEq (mu1, mu2) |> wrap_in_b
  | ProbOf (_, _) -> b

(** Recompute types of compound expressions.

    - updates bounds on integers when they are known (eg. modulo a constant, or
      modulo a size [n], which gives [Int[n]]) *)
let rec recompute_types (e : 'd typed_expr) : 'd typed_expr =
  match e.expr with
  | Id x ->
      { expr = e.expr; tau = get_basic_type x.tau.var_type |> Option.value_exn }
  | ValI n -> { expr = e.expr; tau = TIntegerBounded (BConst n) }
  | ValB _ | ValR _ -> e
  | Unop (op, e) ->
      let e = recompute_types e in
      let tau =
        match op with
        | Not -> TBoolean
        | First -> first_type e.tau |> Option.value_exn
        | Second -> second_type e.tau |> Option.value_exn
      in
      { expr = Unop (op, recompute_types e); tau }
  | Binop (op, e1, e2) ->
      let e1 = recompute_types e1 in
      let e2 = recompute_types e2 in
      let tau =
        match op with
        | Plus -> (
            match (e1.tau, e2.tau) with
            | TIntegerBounded (BConst n1), TIntegerBounded (BConst n2) ->
                TIntegerBounded (BConst (n1 + n2))
            (* A symbolic bound can't be added: fall back to unbounded *)
            | TIntegerBounded (BVar _), TIntegerBounded _
            | TIntegerBounded _, TIntegerBounded (BVar _) ->
                TInteger
            | TInteger, _ | _, TInteger -> TInteger
            | _, _ -> failwith "typecheck failure")
        | Minus ->
            (* I'm doing a minus, the result can be negative *)
            TInteger
        | Times -> (
            match (e1.tau, e2.tau) with
            | TIntegerBounded (BConst n1), TIntegerBounded (BConst n2) ->
                TIntegerBounded (BConst (n1 * n2))
            (* A symbolic bound can't be multiplied: fall back to unbounded *)
            | TIntegerBounded (BVar _), TIntegerBounded _
            | TIntegerBounded _, TIntegerBounded (BVar _) ->
                TInteger
            | TInteger, _ | _, TInteger -> TInteger
            | _, _ -> failwith "typecheck failure")
        | Mod -> (
            match e2.expr with
            (* A size n is typed Int, but [e % n] lies in [0, n) *)
            | Id n when is_size_variable n -> TIntegerBounded (BVar n.id)
            | _ ->
                (* By cases, you can observe that the bound is the same as the bound on e2 *)
                e2.tau)
        | And | Or | Xor | Equal | NotEqual | LessOrEqual | LessThan
        | GreaterOrEqual | GreaterThan ->
            TBoolean
        | Comma -> TPair (e1.tau, e2.tau)
      in
      { expr = Binop (op, e1, e2); tau }
  | TernaryOp (eg, e1, e2) ->
      let eg = recompute_types eg in
      let e1 = recompute_types e1 in
      let e2 = recompute_types e2 in
      let tau =
        match (e1.tau, e2.tau) with
        | TIntegerBounded (BConst n1), TIntegerBounded (BConst n2) ->
            TIntegerBounded (BConst (Int.max n1 n2))
        | TIntegerBounded (BVar a), TIntegerBounded (BVar b)
          when equal_identifier a b ->
            e1.tau
        | TIntegerBounded _, TIntegerBounded _ -> TInteger
        | TInteger, _ | _, TInteger -> TInteger
        | TBoolean, TBoolean | TReal, TReal | TPair _, TPair _ -> e1.tau
        | _ -> failwith "typecheck failure"
      in
      { expr = TernaryOp (eg, e1, e2); tau }
  | DistributionEq _ | ProbOf _ -> e

(* Evaluates a unop if the operand is known enough *)
let eval_unop (op : expr_un_op) (e' : 'd typed_expr) : 'd expr =
  let e = Unop (op, e') in
  match op with
  | Not -> (
      match e'.expr with
      | ValB b -> ValB (not b)
      | Unop (Not, e'') -> e''.expr
      | _ -> e)
  | First -> ( match e'.expr with Binop (Comma, e1, _) -> e1.expr | _ -> e)
  | Second -> ( match e'.expr with Binop (Comma, _, e2) -> e2.expr | _ -> e)

(* Evaluates a binop if the operands are know enough *)
let eval_binop (ops : 'd d_ops) (op : expr_bin_op) (e1 : 'd typed_expr)
    (e2 : 'd typed_expr) : 'd expr =
  let equal_typed_expr = equal_typed_expr ops.equal_d in
  let e = Binop (op, e1, e2) in
  let option_eq ~eq v o = Option.equal eq (Some v) o in
  let first_or_e vals =
    List.find_map ~f:Fn.id vals |> Option.value ~default:e
  in
  let eval_int_op op =
    match (is_vali e1, is_vali e2) with
    | Some n1, Some n2 -> Some (ValI (op n1 n2))
    | _ -> None
  in
  let neutral_int_op neutral =
    if option_eq ~eq:( = ) neutral (is_vali e1) then Some e2.expr
    else if option_eq ~eq:( = ) neutral (is_vali e2) then Some e1.expr
    else None
  in
  let absorb_int_op absorb =
    if option_eq ~eq:( = ) absorb (is_vali e1) then Some (ValI absorb)
    else if option_eq ~eq:( = ) absorb (is_vali e2) then Some (ValI absorb)
    else None
  in
  let eval_bool_op op =
    match (is_valb e1, is_valb e2) with
    | Some b1, Some b2 -> Some (ValB (op b1 b2))
    | _ -> None
  in
  let neutral_bool_op neutral =
    if option_eq ~eq:Bool.( = ) neutral (is_valb e1) then Some e2.expr
    else if option_eq ~eq:Bool.( = ) neutral (is_valb e2) then Some e1.expr
    else None
  in
  let absorb_bool_op absorb =
    if option_eq ~eq:Bool.( = ) absorb (is_valb e1) then Some (ValB absorb)
    else if option_eq ~eq:Bool.( = ) absorb (is_valb e2) then Some (ValB absorb)
    else None
  in
  let eval_xor () =
    match (is_valb e1, is_valb e2) with
    | Some b1, Some b2 -> ValB (Bool.( <> ) b1 b2)
    | Some b1, _ -> if b1 then Unop (Not, e2) else e2.expr
    | _, Some b2 -> if b2 then Unop (Not, e1) else e1.expr
    | None, None -> e
  in
  let eval_int_comp_op op_f =
    match (is_vali e1, is_vali e2) with
    | Some n1, Some n2 -> ValB (op_f n1 n2)
    | _ -> e
  in
  let eval_equal op_f =
    if equal_typed_expr e1 e2 then ValB (op_f true)
    else
      match (e1.expr, e2.expr) with
      | ValB b1, ValB b2 -> ValB (op_f (Bool.equal b1 b2))
      | ValI n1, ValI n2 -> ValB (op_f (Int.equal n1 n2))
      | ValR x1, ValR x2 -> ValB (op_f (Float.equal x1 x2))
      | _ -> e
  in
  match op with
  | Plus -> first_or_e [ eval_int_op ( + ); neutral_int_op 0 ]
  | Minus ->
      first_or_e
        [
          (if option_eq ~eq:( = ) 0 (is_vali e2) then Some e1.expr else None);
          eval_int_op ( - );
        ]
  | Times -> first_or_e [ eval_int_op ( * ); absorb_int_op 0; neutral_int_op 1 ]
  | Mod -> first_or_e [ eval_int_op Int.( % ) ]
  | And ->
      first_or_e
        [ eval_bool_op ( && ); neutral_bool_op true; absorb_bool_op false ]
  | Or ->
      first_or_e
        [ eval_bool_op ( || ); neutral_bool_op false; absorb_bool_op true ]
  | Xor -> eval_xor ()
  | Equal -> eval_equal Fn.id
  | NotEqual -> eval_equal not
  | LessOrEqual -> eval_int_comp_op ( <= )
  | LessThan -> eval_int_comp_op ( < )
  | GreaterOrEqual -> eval_int_comp_op ( >= )
  | GreaterThan -> eval_int_comp_op ( > )
  | Comma -> (
      (* (fst p, snd p) = p *)
      match (e1.expr, e2.expr) with
      | Unop (First, e1'), Unop (Second, e2') ->
          if equal_typed_expr e1' e2' then e1'.expr else e
      | _ -> e)

(** Domain-specific simplifications, one module each under
    [expr_simplifications/], applied in this order. They only rearrange syntax
    and never look inside a distribution, so they need no {!d_ops}.

    To add one: write a module exposing
    [simplify : 'd typed_expr -> 'd typed_expr] that returns its input
    physically unchanged when it does not fire (that is how {!simplify_expr}
    knows whether to re-run its core pass), and add a line here. *)
let domain_simplifications (e : 'd typed_expr) : 'd typed_expr =
  e |> Expr_simplifications.Mod_arith.simplify

(** Simplify expressions in various ways.

    - Equality normalization. See [normalize_equalities].
    - Equality evaluation. Replace an equality with true if the terms are equal
      in OCaml.
    - Boolean and arithmetic computation. Evaluates boolean and arithemtic
      operations if their operands are know enough. This includes stuff as
      identity or absorbing elements.
    - [b ? e : e] becomes [e]
    - Domain-specific rewrites. See [domain_simplifications]. *)
let simplify_expr (ops : 'd d_ops) (e : 'd typed_expr) : 'd typed_expr =
  let equal_typed_expr = equal_typed_expr ops.equal_d in
  let rec go e =
    let wrap_in_tau e1 = { expr = e1; tau = e.tau } in
    (* Splits a pair-typed [e1 rel e2] into [combine_op] of [leaf_op] between
       corresponding components (eg. [Equal]/[And] for equality, by De Morgan
       [NotEqual]/[Or] for disequality), recursing through [go] so nested
       pairs (ie. tuples) fully flatten in one pass. Falls back to
       [eval_binop fallback_op] on non-pair types. [e1] and [e2] must already
       be simplified. *)
    let split_pair_relation (combine_op : expr_bin_op) (op : expr_bin_op)
        (e1 : 'd typed_expr) (e2 : 'd typed_expr) : 'd typed_expr =
      match e1.tau with
      | TPair (tau1, tau2) ->
          let proj_first (x : 'd typed_expr) : 'd typed_expr =
            { expr = Unop (First, x); tau = tau1 }
          in
          let proj_second (x : 'd typed_expr) : 'd typed_expr =
            { expr = Unop (Second, x); tau = tau2 }
          in
          let leaf (a : 'd typed_expr) (b : 'd typed_expr) : 'd typed_expr =
            { expr = Binop (op, a, b); tau = TBoolean }
          in
          go
            {
              expr =
                Binop
                  ( combine_op,
                    leaf (proj_first e1) (proj_first e2),
                    leaf (proj_second e1) (proj_second e2) );
              tau = TBoolean;
            }
      | TBoolean | TIntegerBounded _ | TInteger | TReal ->
          eval_binop ops op e1 e2 |> wrap_in_tau
    in
    match e.expr with
    | Id _ | ValI _ | ValB _ | ValR _ -> e
    | Unop (Not, { expr = ValB b; tau = TBoolean }) ->
        ValB (not b) |> wrap_in_tau
    | Unop (op, e1) ->
        let e1 = go e1 in
        eval_unop op e1 |> wrap_in_tau
    | Binop (Equal, e1, e2) -> split_pair_relation And Equal (go e1) (go e2)
    | Binop (NotEqual, e1, e2) ->
        (* TODO I think the `go` recrsive calls are redundant in the TPair case of eval, will check later *)
        split_pair_relation Or NotEqual (go e1) (go e2)
    | Binop (op, e1, e2) ->
        let e1 = go e1 in
        let e2 = go e2 in
        eval_binop ops op e1 e2 |> wrap_in_tau
    | TernaryOp (eg, e1, e2) -> (
        let eg = go eg in
        let e1 = go e1 in
        let e2 = go e2 in
        match is_valb eg with
        | None ->
            if equal_typed_expr e1 e2 then e1
            else TernaryOp (eg, e1, e2) |> wrap_in_tau
        | Some false -> e2
        | Some true -> e1)
    | DistributionEq (mu1, mu2) ->
        if ops.equal_d mu1 mu2 then ValB true |> wrap_in_tau else e
    | ProbOf _ -> e
  in
  (* Core pass first, so literals and ternaries are already folded when the
     domain rewrites look at the term. A domain rewrite can in turn expose
     something the core pass folds -- [((x % 5) + y) % 5 = (x + y) % 5]
     becomes [E = E], which [eval_equal] turns into [true] -- so the core pass
     runs once more, but only when a domain rewrite fired. Equalities are
     normalized last, since the rewrites change the structure they order by. *)
  let e = go e in
  let e' = domain_simplifications e in
  let e = if phys_equal e' e then e else go e' in
  normalize_equalities ops e

(** The set of variables in an expression. *)
let rec fv_expr (ops : 'd d_ops) (a : 'd typed_expr) : var_set =
  let go = fv_expr ops in
  match a.expr with
  | Id x -> Freevars.fv_identifier x
  | ValI _ | ValB _ | ValR _ -> empty (module String)
  | Unop (_, a1) -> go a1
  | Binop (_, a1, a2) -> union (go a1) (go a2)
  | TernaryOp (ag, a1, a2) -> union (union (go ag) (go a1)) (go a2)
  | DistributionEq (mu1, mu2) -> union (ops.fv_d mu1) (ops.fv_d mu2)
  | ProbOf (mu, _) -> ops.fv_d mu

(** The set of variables in an expression, annotated *)
let rec fv_annotated_expr (ops : 'd d_ops) (a : 'd typed_expr) :
    annotated_identifier list =
  let go = fv_annotated_expr ops in
  match a.expr with
  | Id x -> [ x ]
  | ValI _ | ValB _ | ValR _ -> []
  | Unop (_, a) -> go a
  | Binop (_, a1, a2) ->
      let var1 = go a1 in
      let var2 = go a2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | TernaryOp (ag, a1, a2) ->
      let varg = go ag in
      let var1 = go a1 in
      let var2 = go a2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) varg var1
      |> List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | DistributionEq (mu1, mu2) ->
      let var1 = ops.fv_annotated_d mu1 in
      let var2 = ops.fv_annotated_d mu2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | ProbOf (mu, _) -> ops.fv_annotated_d mu

(** Every occurrence of [x] in [a], in traversal order and not deduplicated.

    {!fv_annotated_expr} collapses occurrences by name, on the assumption stated
    in its own comments that a variable always carries the same annotation. This
    is how a caller checks that assumption rather than relying on it. Does not
    descend into distributions: the only caller checks a [Bind] binder, which by
    construction cannot occur inside one. *)
let occurrences_expr (x : identifier) :
    'd typed_expr -> annotated_identifier list =
  let rec go a =
    match a.expr with
    | Id y -> if equal_identifier y.id x then [ y ] else []
    | ValI _ | ValB _ | ValR _ | DistributionEq _ | ProbOf _ -> []
    | Unop (_, a1) -> go a1
    | Binop (_, a1, a2) -> go a1 @ go a2
    | TernaryOp (ag, a1, a2) -> go ag @ go a1 @ go a2
  in
  go

(* Substitutions *)
let value_of_typed_expr (e : 'd typed_expr) : value option =
  match e.expr with
  | ValI n -> Some (IntegerV n)
  | ValB b -> Some (BooleanV b)
  | ValR x -> Some (RealV x)
  | Id _ | Unop _ | Binop _ | TernaryOp _ | DistributionEq _ | ProbOf _ -> None

(** Rewrites every occurrence of [oldx] with [f_var], and every distribution
    with [f_d]. The traversal shared by {!rename_var_expr} and
    {!alpha_rename_expr}, which differ only in what they do at those two kinds
    of leaf. *)
let map_var_expr (oldx : identifier)
    (f_var : annotated_identifier -> annotated_identifier) (f_d : 'd -> 'd)
    (a : 'd typed_expr) : 'd typed_expr =
  let rec go a =
    match a.expr with
    | Id x ->
        let expr : 'd expr =
          Id (if equal_identifier x.id oldx then f_var x else x)
        in
        { expr; tau = a.tau }
    | ValI _ | ValB _ | ValR _ -> a
    | Unop (op, a1) -> { expr = Unop (op, go a1); tau = a.tau }
    | Binop (op, a1, a2) -> { expr = Binop (op, go a1, go a2); tau = a.tau }
    | TernaryOp (ag, a1, a2) ->
        { expr = TernaryOp (go ag, go a1, go a2); tau = a.tau }
    | DistributionEq (mu1, mu2) ->
        { expr = DistributionEq (f_d mu1, f_d mu2); tau = a.tau }
    | ProbOf (mu, va) -> { expr = ProbOf (f_d mu, va); tau = a.tau }
  in
  go a

let rename_var_expr (ops : 'd d_ops) (oldx : identifier)
    (newx : annotated_identifier) (a : 'd typed_expr) : 'd typed_expr =
  map_var_expr oldx (Fn.const newx) (ops.rename_var_d oldx newx) a
  |> simplify_expr ops

let alpha_rename_expr (ops : 'd d_ops) (x : identifier) (z : identifier)
    (a : 'd typed_expr) : 'd typed_expr =
  if equal_identifier x z then a
  else
    map_var_expr x (fun y -> { y with id = z }) (ops.alpha_rename_d x z) a
    |> simplify_expr ops

let replace_var_expr (ops : 'd d_ops) (x : annotated_identifier) (v : value)
    (a : 'd typed_expr) : 'd typed_expr Or_error.t =
  (* Makes an expression of value v and checks it has the same type as x *)
  let v_expr = typed_expr_of_value v in
  let%bind () =
    match x.tau with
    | { var_type = TDistribution _; _ } ->
        Or_error.error_string "Can't replace a distribution variable"
    | { var_type = TBasic tau_x; qualifier = _ } -> (
        match (tau_x, v) with
        | TIntegerBounded (BConst max), IntegerV n ->
            if Int.between ~low:0 ~high:(max - 1) n then return ()
            else
              Or_error.errorf
                "Error in replacement: %d is out of bounds for type %s" n
                (show_basic_var_type tau_x)
        | TIntegerBounded (BVar _), IntegerV n ->
            (* The bound is symbolic, so it can't be checked statically *)
            Or_error.errorf
              "Error in replacement: can't check statically that %d is within \
               the symbolic bound of type %s"
              n
              (show_basic_var_type tau_x)
        | _ ->
            Result.ok_if_true
              (is_same_type tau_x v_expr.tau)
              ~error:
                (Error.createf "Type mismatch in replacement: %s -> %s"
                   (show_basic_var_type tau_x)
                   (show_value v)))
  in
  let rec go (a : 'd typed_expr) =
    let warp_a_type expr = { expr; tau = a.tau } in
    match a.expr with
    (* Up to bounds: an occurrence whose integer width drifted from [x]'s is
       still the same variable, and leaving it behind would turn it into a free
       one that nothing downstream can recognise as stale. *)
    | Id y ->
        if equal_annotated_identifier_upto_bounds x y then return v_expr
        else return a
    | ValI _ | ValB _ | ValR _ -> return a
    | Unop (op, a1) ->
        let%map a1' = go a1 in
        Unop (op, a1') |> warp_a_type
    | Binop (op, a1, a2) ->
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (Binop (op, a1', a2') |> warp_a_type)
    | TernaryOp (ag, a1, a2) ->
        let%bind ag' = go ag in
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (TernaryOp (ag', a1', a2') |> warp_a_type)
    | DistributionEq (mu1, mu2) ->
        let%bind mu1' = ops.replace_var_d x v mu1 in
        let%bind mu2' = ops.replace_var_d x v mu2 in
        return (DistributionEq (mu1', mu2') |> warp_a_type)
    | ProbOf (mu, va) ->
        let%bind mu = ops.replace_var_d x v mu in
        return (ProbOf (mu, va) |> warp_a_type)
  in
  go a >>| simplify_expr ops

let subst_var_expr (ops : 'd d_ops) (x : annotated_identifier)
    (subst : 'd typed_expr) (a : 'd typed_expr) : 'd typed_expr Or_error.t =
  let rec go (a : 'd typed_expr) =
    let warp_a_type expr = { expr; tau = a.tau } in
    match a.expr with
    (* Up to bounds, for the same reason as in [replace_var_expr]. *)
    | Id y ->
        if equal_annotated_identifier_upto_bounds x y then
          match y.tau with
          | { var_type = TDistribution _; _ } ->
              Or_error.error_string "Can't substitute a distribution variable"
          | { var_type = TBasic tau_y; qualifier = _ } ->
              let%bind () =
                Result.ok_if_true
                  (is_same_type tau_y subst.tau)
                  ~error:
                    (Error.of_string "Replacement expresion has different type")
              in
              return subst
        else return a
    | ValI _ | ValB _ | ValR _ -> return a
    | Unop (op, a1) ->
        let%map a1' = go a1 in
        Unop (op, a1') |> warp_a_type
    | Binop (op, a1, a2) ->
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (Binop (op, a1', a2') |> warp_a_type)
    | TernaryOp (ag, a1, a2) ->
        let%bind ag' = go ag in
        let%bind a1' = go a1 in
        let%bind a2' = go a2 in
        return (TernaryOp (ag', a1', a2') |> warp_a_type)
    | DistributionEq (mu1, mu2) ->
        (* The substitution fails if the variable is free in mu/mu' and subst is not a value *)
        let fvs = union (ops.fv_d mu1) (ops.fv_d mu2) in
        if mem fvs x.id then
          let%bind v =
            value_of_typed_expr subst
            |> Result.of_option
                 ~error:
                   (Error.createf
                      "can't replace variable %s with expression because it \
                       appears in a distribution"
                      x.id)
          in
          let%bind mu1' = ops.replace_var_d x v mu1 in
          let%bind mu2' = ops.replace_var_d x v mu2 in
          DistributionEq (mu1', mu2') |> warp_a_type |> return
        else return a
    | ProbOf (mu, va) ->
        let fvs = ops.fv_d mu in
        if mem fvs x.id then
          let%bind v =
            value_of_typed_expr subst
            |> Result.of_option
                 ~error:
                   (Error.createf
                      "can't replace variable %s with expression because it \
                       appears in a distribution"
                      x.id)
          in
          let%bind mu = ops.replace_var_d x v mu in
          ProbOf (mu, va) |> warp_a_type |> return
        else return a
  in
  go a >>| simplify_expr ops

let replace_distr_expr (ops : 'd d_ops) (x : annotated_identifier) (eta : 'd)
    (a : 'd typed_expr) : 'd typed_expr Or_error.t =
  let rec go (a : 'd typed_expr) =
    let warp_a_type expr = return { expr; tau = a.tau } in
    match a.expr with
    | Id _ | ValI _ | ValB _ | ValR _ -> return a
    | Unop (op, a1) ->
        let%bind a1 = go a1 in
        Unop (op, a1) |> warp_a_type
    | Binop (op, a1, a2) ->
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        Binop (op, a1, a2) |> warp_a_type
    | TernaryOp (ag, a1, a2) ->
        let%bind ag = go ag in
        let%bind a1 = go a1 in
        let%bind a2 = go a2 in
        TernaryOp (ag, a1, a2) |> warp_a_type
    | DistributionEq (mu1, mu2) ->
        let%bind mu1' = ops.replace_distr_d x eta mu1 in
        let%bind mu2' = ops.replace_distr_d x eta mu2 in
        DistributionEq (mu1', mu2') |> warp_a_type
    | ProbOf (mu, v) ->
        let%bind mu = ops.replace_distr_d x eta mu in
        ProbOf (mu, v) |> warp_a_type
  in
  go a >>| simplify_expr ops

(* Subexpressions *)
let replace_subexpression (ops : 'd d_ops) (e_in : 'd typed_expr)
    (x : annotated_identifier) (e : 'd typed_expr) : 'd typed_expr option =
  let equal_typed_expr = equal_typed_expr ops.equal_d in
  let rec go (a : 'd typed_expr) : 'd typed_expr * bool =
    if equal_typed_expr e_in a then ({ expr = Id x; tau = e_in.tau }, true)
    else
      let warp_a_type expr = { expr; tau = a.tau } in
      match a.expr with
      | Id _ | ValI _ | ValB _ | ValR _ -> (a, false)
      | Unop (op, a1) ->
          let a1, found = go a1 in
          if found then (warp_a_type (Unop (op, a1)), true) else (a, false)
      | Binop (op, a1, a2) ->
          let a1, found1 = go a1 in
          let a2, found2 = go a2 in
          if found1 || found2 then (warp_a_type (Binop (op, a1, a2)), true)
          else (a, false)
      | TernaryOp (ag, a1, a2) ->
          let ag, foundg = go ag in
          let a1, found1 = go a1 in
          let a2, found2 = go a2 in
          if foundg || found1 || found2 then
            (warp_a_type (TernaryOp (ag, a1, a2)), true)
          else (a, false)
      | DistributionEq _ | ProbOf _ -> (a, false)
  in
  if
    not
      (Option.equal is_same_type (Some e_in.tau)
         (get_basic_type x.tau.var_type))
  then failwith "bad variable type in replacement"
  else
    let e', found = go e in
    if found then Some e' else None

(** See the [.mli] for the contract. *)
let replace_subexpressions (ops : 'd d_ops)
    (rewrites : ('d typed_expr * 'd typed_expr) list) (e : 'd typed_expr) :
    'd typed_expr * bool =
  let equal_typed_expr = equal_typed_expr ops.equal_d in
  let rec go (a : 'd typed_expr) : 'd typed_expr * bool =
    (* Top-down: a node that matches is replaced whole, and its subterms are
       not visited. That is what makes the largest match win when [rewrites]
       contains nested patterns. *)
    match
      List.find rewrites ~f:(fun (pattern, _) -> equal_typed_expr pattern a)
    with
    | Some (_, replacement) -> (replacement, true)
    | None -> (
        let warp_a_type expr = { expr; tau = a.tau } in
        match a.expr with
        | Id _ | ValI _ | ValB _ | ValR _ -> (a, false)
        | Unop (op, a1) ->
            let a1, found = go a1 in
            if found then (warp_a_type (Unop (op, a1)), true) else (a, false)
        | Binop (op, a1, a2) ->
            let a1, found1 = go a1 in
            let a2, found2 = go a2 in
            if found1 || found2 then (warp_a_type (Binop (op, a1, a2)), true)
            else (a, false)
        | TernaryOp (ag, a1, a2) ->
            let ag, foundg = go ag in
            let a1, found1 = go a1 in
            let a2, found2 = go a2 in
            if foundg || found1 || found2 then
              (warp_a_type (TernaryOp (ag, a1, a2)), true)
            else (a, false)
        | DistributionEq _ | ProbOf _ -> (a, false))
  in
  go e

(** Decides whether two expressions e1 and e2 are equal, syntactically. *)
let are_expr_equal (ops : 'd d_ops) (e1 : 'd typed_expr) (e2 : 'd typed_expr) :
    bool =
  equal_typed_expr ops.equal_d (simplify_expr ops e1) (simplify_expr ops e2)

(* ========================================================================== *)
(* Specializations at [nothing], for the body of a [Distribution.Bind]. *)

let normalize_equalities_pure = normalize_equalities pure_ops
let simplify_expr_pure = simplify_expr pure_ops
let fv_pure_expr = fv_expr pure_ops
let fv_annotated_pure_expr = fv_annotated_expr pure_ops
let rename_var_pure_expr = rename_var_expr pure_ops
let alpha_rename_pure_expr = alpha_rename_expr pure_ops
let replace_var_pure_expr = replace_var_expr pure_ops
let subst_var_pure_expr = subst_var_expr pure_ops
let are_pure_expr_equal = are_expr_equal pure_ops
