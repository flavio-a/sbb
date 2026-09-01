(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Types
open Program_states
open Freevars
open Distribution
open Base
open Base.Set
open Base.Or_error.Let_syntax

(* Unary operators on expressions *)
type expr_un_op =
  (* Unary operations on numbers and booleans *)
  | Not [@printer fun fmt () -> fprintf fmt "¬"]
  (* Pairs destructors *)
  | First [@printer fun fmt () -> fprintf fmt "fst"]
  | Second [@printer fun fmt () -> fprintf fmt "snd"]
[@@deriving eq, show { with_path = false }]

(* Binary operators on expressions *)
type expr_bin_op =
  (* Binary operations between numbers and booleans *)
  | Plus [@printer fun fmt () -> fprintf fmt "+"]
  | Minus [@printer fun fmt () -> fprintf fmt "-"]
  | Times [@printer fun fmt () -> fprintf fmt "*"]
  | And [@printer fun fmt () -> fprintf fmt "∧"]
  | Or [@printer fun fmt () -> fprintf fmt "∨"]
  | Xor [@printer fun fmt () -> fprintf fmt "⊕"]
  | Mod [@printer fun fmt () -> fprintf fmt "%%"]
  (* Comparison operators on expressions *)
  | Equal [@printer fun fmt () -> fprintf fmt "="]
  | NotEqual [@printer fun fmt () -> fprintf fmt "≠"]
  | LessOrEqual [@printer fun fmt () -> fprintf fmt "≤"]
  | LessThan [@printer fun fmt () -> fprintf fmt "<"]
  | GreaterOrEqual [@printer fun fmt () -> fprintf fmt "≥"]
  | GreaterThan [@printer fun fmt () -> fprintf fmt ">"]
  (* Constructor for pairs *)
  | Comma [@printer fun fmt () -> fprintf fmt ","]
[@@deriving eq, show { with_path = false }]

(* Arithmetic expressions *)
type expr =
  | Id of annotated_identifier [@printer fun fmt id -> fprintf fmt "%s" id.id]
  | ValI of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | ValB of bool [@printer fun fmt b -> fprintf fmt "%b" b]
  | ValR of float [@printer fun fmt v -> fprintf fmt "%.2f" v]
  | Unop of expr_un_op * typed_expr
      [@printer
        fun fmt (op, a1) ->
          fprintf fmt "%s(%s)" (show_expr_un_op op) (show_expr a1.expr)]
  | Binop of expr_bin_op * typed_expr * typed_expr
      [@printer
        fun fmt (op, a1, a2) ->
          fprintf fmt "%s %s %s" (show_expr a1.expr) (show_expr_bin_op op)
            (show_expr a2.expr)]
  | TernaryOp of typed_expr * typed_expr * typed_expr
      [@printer
        fun fmt (ag, a1, a2) ->
          fprintf fmt "%s ? %s : %s" (show_expr ag.expr) (show_expr a1.expr)
            (show_expr a2.expr)]
  | DistributionEq of distribution * distribution
      [@printer
        fun fmt (mu1, mu2) ->
          fprintf fmt "%s = %s" (show_distribution mu1) (show_distribution mu2)]
  | ProbOf of distribution * value
      [@printer
        fun fmt (mu, v) ->
          fprintf fmt "%s(%s)" (show_distribution mu) (show_value v)]
[@@deriving eq, show { with_path = false }]

and typed_expr = { expr : expr; tau : basic_var_type [@equal is_same_type] }
[@@deriving eq, show { with_path = false }]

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

let is_id (e : typed_expr) : annotated_identifier option =
  match e.expr with Id x -> Some x | _ -> None

let is_valb (e : typed_expr) : bool option =
  match e.expr with ValB b -> Some b | _ -> None

let is_vali (e : typed_expr) : int option =
  match e.expr with ValI n -> Some n | _ -> None

let is_equality (e : typed_expr) : (typed_expr * typed_expr) option =
  match e.expr with Binop (Equal, e1, e2) -> Some (e1, e2) | _ -> None

let is_distribution_eq (e : typed_expr) : (distribution * distribution) option =
  match e.expr with DistributionEq (mu1, mu2) -> Some (mu1, mu2) | _ -> None

(* Splits an expresison b in a list of exprs that are conjoined in b. *)
let rec split_and (b : typed_expr) : typed_expr list =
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

let rec typed_expr_of_value (v : value) : typed_expr =
  match v with
  | BooleanV b -> { expr = ValB b; tau = TBoolean }
  | IntegerV n -> { expr = ValI n; tau = TIntegerBounded (n + 1) }
  | RealV x -> { expr = ValR x; tau = TReal }
  | PairV (v1, v2) ->
      let v1 = typed_expr_of_value v1 in
      let v2 = typed_expr_of_value v2 in
      { expr = Binop (Comma, v1, v2); tau = TPair (v1.tau, v2.tau) }

(* Goes through an assertion and "normalizes" equalities. Normalized equalities
   have identifiers on the left first, and if both LHS and RHS are identifiers
   they are sorted (lexicografically). *)
let rec normalize_equalities (b : typed_expr) : typed_expr =
  let wrap_in_b expr = { expr; tau = b.tau } in
  match b.expr with
  | Binop (Equal, b1, b2) ->
      let b1 = normalize_equalities b1 in
      let b2 = normalize_equalities b2 in
      (match (is_id b1, is_id b2) with
        | None, None -> (b1, b2)
        | Some _, None -> (b1, b2)
        | None, Some _ -> (b2, b1)
        | Some x1, Some x2 ->
            if le_identifiers_kind x1 x2 then (b1, b2) else (b2, b1))
      |> fun (b1, b2) -> Binop (Equal, b1, b2) |> wrap_in_b
  | Id _ | ValI _ | ValB _ | ValR _ -> b
  | Unop (op, b') -> Unop (op, normalize_equalities b') |> wrap_in_b
  | Binop (op, b1, b2) ->
      Binop (op, normalize_equalities b1, normalize_equalities b2) |> wrap_in_b
  | TernaryOp (bg, b1, b2) ->
      TernaryOp
        ( normalize_equalities bg,
          normalize_equalities b1,
          normalize_equalities b2 )
      |> wrap_in_b
  | DistributionEq (mu1, mu2) ->
      (match (is_distribution_id mu1, is_distribution_id mu2) with
        | None, None -> (mu1, mu2)
        | Some _, None -> (mu1, mu2)
        | None, Some _ -> (mu2, mu1)
        | Some x1, Some x2 ->
            if le_identifiers_kind x1 x2 then (mu1, mu2) else (mu2, mu1))
      |> fun (mu1, mu2) -> DistributionEq (mu1, mu2) |> wrap_in_b
  | ProbOf (_, _) -> b

(** Recompute types of compound expressions.

    - updates bounds on integers when they are known (eg. modulo a constant) *)
let rec recompute_types (e : typed_expr) : typed_expr =
  match e.expr with
  | Id x ->
      { expr = e.expr; tau = get_basic_type x.tau.var_type |> Option.value_exn }
  | ValI n -> { expr = e.expr; tau = TIntegerBounded n }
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
            | TIntegerBounded n1, TIntegerBounded n2 -> TIntegerBounded (n1 + n2)
            | TInteger, _ | _, TInteger -> TInteger
            | _, _ -> failwith "typecheck failure")
        | Minus ->
            (* I'm doing a minus, the result can be negative *)
            TInteger
        | Times -> (
            match (e1.tau, e2.tau) with
            | TIntegerBounded n1, TIntegerBounded n2 -> TIntegerBounded (n1 * n2)
            | TInteger, _ | _, TInteger -> TInteger
            | _, _ -> failwith "typecheck failure")
        | Mod ->
            (* By cases, you can observe that the bound is the same as the bound on e2 *)
            e2.tau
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
        | TIntegerBounded n1, TIntegerBounded n2 ->
            TIntegerBounded (Int.max n1 n2)
        | TInteger, _ | _, TInteger -> TInteger
        | TBoolean, TBoolean | TReal, TReal | TPair _, TPair _ -> e1.tau
        | _ -> failwith "typecheck failure"
      in
      { expr = TernaryOp (eg, e1, e2); tau }
  | DistributionEq _ | ProbOf _ -> e

(* Evaluates a unop if the operand is known enough *)
let eval_unop (op : expr_un_op) (e' : typed_expr) : expr =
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
let eval_binop (op : expr_bin_op) (e1 : typed_expr) (e2 : typed_expr) : expr =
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

(** Simplify expressions in various ways.

    - Equality normalization. See [normalize_equalities].
    - Equality evaluation. Replace an equality with true if the terms are equal
      in OCaml.
    - Boolean and arithmetic computation. Evaluates boolean and arithemtic
      operations if their operands are know enough. This includes stuff as
      identity or absorbing elements.
    - [b ? e : e] becomes [e] *)
let simplify_expr (e : typed_expr) : typed_expr =
  let rec go e =
    let wrap_in_tau e1 = { expr = e1; tau = e.tau } in
    (* Splits a pair-typed [e1 rel e2] into [combine_op] of [leaf_op] between
       corresponding components (eg. [Equal]/[And] for equality, by De Morgan
       [NotEqual]/[Or] for disequality), recursing through [go] so nested
       pairs (ie. tuples) fully flatten in one pass. Falls back to
       [eval_binop fallback_op] on non-pair types. [e1] and [e2] must already
       be simplified. *)
    let split_pair_relation (combine_op : expr_bin_op) (op : expr_bin_op)
        (e1 : typed_expr) (e2 : typed_expr) : typed_expr =
      match e1.tau with
      | TPair (tau1, tau2) ->
          let proj_first (x : typed_expr) : typed_expr =
            { expr = Unop (First, x); tau = tau1 }
          in
          let proj_second (x : typed_expr) : typed_expr =
            { expr = Unop (Second, x); tau = tau2 }
          in
          let leaf (a : typed_expr) (b : typed_expr) : typed_expr =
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
          eval_binop op e1 e2 |> wrap_in_tau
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
        eval_binop op e1 e2 |> wrap_in_tau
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
        if equal_distribution mu1 mu2 then ValB true |> wrap_in_tau else e
    | ProbOf _ -> e
  in
  go e |> normalize_equalities

(** The set of variables in an expression. *)
let rec fv_expr (a : typed_expr) : var_set =
  match a.expr with
  | Id x -> singleton (module String) x.id
  | ValI _ | ValB _ | ValR _ -> empty (module String)
  | Unop (_, a1) -> fv_expr a1
  | Binop (_, a1, a2) -> union (fv_expr a1) (fv_expr a2)
  | TernaryOp (ag, a1, a2) ->
      union (union (fv_expr ag) (fv_expr a1)) (fv_expr a2)
  | DistributionEq (mu1, mu2) ->
      union (fv_distribution mu1) (fv_distribution mu2)
  | ProbOf (mu, _) -> fv_distribution mu

(** The set of variables in an expression, annotated *)
let rec fv_annotated_expr (a : typed_expr) : annotated_identifier list =
  match a.expr with
  | Id x -> [ x ]
  | ValI _ | ValB _ | ValR _ -> []
  | Unop (_, a) -> fv_annotated_expr a
  | Binop (_, a1, a2) ->
      let var1 = fv_annotated_expr a1 in
      let var2 = fv_annotated_expr a2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | TernaryOp (ag, a1, a2) ->
      let varg = fv_annotated_expr ag in
      let var1 = fv_annotated_expr a1 in
      let var2 = fv_annotated_expr a2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) varg var1
      |> List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | DistributionEq (mu1, mu2) ->
      let var1 = fv_annotated_distribution mu1 in
      let var2 = fv_annotated_distribution mu2 in
      (* Assumes typechecking, so a var has always the same type *)
      List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
      |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
          String.equal x1.id x2.id)
  | ProbOf (mu, _) -> fv_annotated_distribution mu

(* Substitutions *)
let value_of_typed_expr (e : typed_expr) : value option =
  match e.expr with
  | ValI n -> Some (IntegerV n)
  | ValB b -> Some (BooleanV b)
  | ValR x -> Some (RealV x)
  | Id _ | Unop _ | Binop _ | TernaryOp _ | DistributionEq _ | ProbOf _ -> None

let rename_var_expr (oldx : identifier) (newx : annotated_identifier)
    (a : typed_expr) : typed_expr =
  let rec go a =
    match a.expr with
    | Id x ->
        let expr : expr = Id (if equal_identifier x.id oldx then newx else x) in
        { expr; tau = a.tau }
    | ValI _ | ValB _ | ValR _ -> a
    | Unop (op, a1) -> { expr = Unop (op, go a1); tau = a.tau }
    | Binop (op, a1, a2) -> { expr = Binop (op, go a1, go a2); tau = a.tau }
    | TernaryOp (ag, a1, a2) ->
        { expr = TernaryOp (go ag, go a1, go a2); tau = a.tau }
    | DistributionEq (mu1, mu2) ->
        {
          expr =
            DistributionEq
              ( rename_var_distribution oldx newx mu1,
                rename_var_distribution oldx newx mu2 );
          tau = a.tau;
        }
    | ProbOf (mu, va) ->
        {
          expr = ProbOf (rename_var_distribution oldx newx mu, va);
          tau = a.tau;
        }
  in
  go a |> simplify_expr

let replace_var_expr (x : annotated_identifier) (v : value) (a : typed_expr) :
    typed_expr Or_error.t =
  (* Makes an expression of value v and checks it has the same type as x *)
  let v_expr = typed_expr_of_value v in
  let%bind () =
    match x.tau with
    | { var_type = TDistribution _; _ } ->
        Or_error.error_string "Can't replace a distribution variable"
    | { var_type = TBasic tau_x; qualifier = _ } -> (
        match (tau_x, v) with
        | TIntegerBounded max, IntegerV n ->
            if Int.between ~low:0 ~high:(max - 1) n then return ()
            else
              Or_error.errorf
                "Error in replacement: %d is out of bounds for type %s" n
                (show_basic_var_type tau_x)
        | _ ->
            Result.ok_if_true
              (is_same_type tau_x v_expr.tau)
              ~error:
                (Error.createf "Type mismatch in replacement: %s -> %s"
                   (show_basic_var_type tau_x)
                   (show_value v)))
  in
  let rec go (a : typed_expr) =
    let warp_a_type expr = { expr; tau = a.tau } in
    match a.expr with
    | Id y -> if equal_annotated_identifier x y then return v_expr else return a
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
        let%bind mu1' = replace_var_distribution x v mu1 in
        let%bind mu2' = replace_var_distribution x v mu2 in
        return (DistributionEq (mu1', mu2') |> warp_a_type)
    | ProbOf (mu, va) ->
        let%bind mu = replace_var_distribution x v mu in
        return (ProbOf (mu, va) |> warp_a_type)
  in
  go a >>| simplify_expr

let subst_var_expr (x : annotated_identifier) (subst : typed_expr)
    (a : typed_expr) : typed_expr Or_error.t =
  let rec go (a : typed_expr) =
    let warp_a_type expr = { expr; tau = a.tau } in
    match a.expr with
    | Id y ->
        if equal_annotated_identifier x y then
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
        let fvs = union (fv_distribution mu1) (fv_distribution mu2) in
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
          let%bind mu1' = replace_var_distribution x v mu1 in
          let%bind mu2' = replace_var_distribution x v mu2 in
          DistributionEq (mu1', mu2') |> warp_a_type |> return
        else return a
    | ProbOf (mu, va) ->
        let fvs = fv_distribution mu in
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
          let%bind mu = replace_var_distribution x v mu in
          ProbOf (mu, va) |> warp_a_type |> return
        else return a
  in
  go a >>| simplify_expr

let replace_distr_expr (x : annotated_identifier) (eta : distribution)
    (a : typed_expr) : typed_expr Or_error.t =
  let rec go (a : typed_expr) =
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
        let%bind mu1' = replace_distr_distribution x eta mu1 in
        let%bind mu2' = replace_distr_distribution x eta mu2 in
        DistributionEq (mu1', mu2') |> warp_a_type
    | ProbOf (mu, v) ->
        let%bind mu = replace_distr_distribution x eta mu in
        ProbOf (mu, v) |> warp_a_type
  in
  go a >>| simplify_expr

(* Subexpressions *)
let replace_subexpression (e_in : typed_expr) (x : annotated_identifier)
    (e : typed_expr) : typed_expr option =
  let rec go (a : typed_expr) : typed_expr * bool =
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

(** Decides whether two expressions e1 and e2 are equal, syntactically. *)
let are_expr_equal (e1 : typed_expr) (e2 : typed_expr) : bool =
  equal_typed_expr (simplify_expr e1) (simplify_expr e2)
