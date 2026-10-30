(** Internal representation (IR) for expressions

    Expressions are internally annotated with types and some other useful
    information. *)

open Base

(* Identifiers *)
type identifier = string [@@deriving eq, show, ord]

(* Bound of a bounded integer type or of a uniform distribution *)
type int_bound =
  | BConst of int [@printer fun fmt n -> fprintf fmt "%d" n]
  | BVar of identifier [@printer fun fmt x -> fprintf fmt "%s" x]
[@@deriving eq, show { with_path = false }]

(* Basic (ie. not distributions) types *)
type basic_var_type =
  | TBoolean [@printer fun fmt () -> fprintf fmt "Bool"]
  | TIntegerBounded of int_bound
      [@printer fun fmt b -> fprintf fmt "Int[%a]" pp_int_bound b]
  | TInteger [@printer fun fmt () -> fprintf fmt "Int"]
  | TReal [@printer fun fmt () -> fprintf fmt "Real"]
  | TPair of basic_var_type * basic_var_type
      [@printer
        fun fmt (t1, t2) ->
          fprintf fmt "(%s, %s)" (show_basic_var_type t1)
            (show_basic_var_type t2)]
[@@deriving eq, show { with_path = false }]

(* Type of variables *)
type var_type =
  | TBasic of basic_var_type [@printer pp_basic_var_type]
  | TDistribution of basic_var_type
      [@printer
        fun fmt t ->
          fprintf fmt "Distr(";
          pp_basic_var_type fmt t;
          fprintf fmt ")"]
[@@deriving eq, show { with_path = false }]

(* Order here is important for ord: `compare_var_qualifier` drives
   `Expr_gen.le_identifiers_kind`, which decides which side of an equality is
   the definiendum. Later constructors get defined in terms of earlier ones.

   `VarBind` therefore comes first, at the least-definable end: it qualifies the
   variable bound by a `Distribution.Bind`, which is local to that
   distribution's body and must never become the left-hand side of a
   definitional equality.

   `VarConditioning` is next, for the same kind of reason: `As_rewrite` refuses
   to rewrite a conditioning variable (it is only ever resolved by
   instantiation), so an equality between a conditioning variable and any
   other must define the other in terms of it. `Steps_spec.C_cons` relies on
   this when it relates a goal's binder `w` (universal) to P's `v` through
   `[w = v]`.

   `VarSize` comes right after `VarBind`, also at the least-definable end: a
   size variable `n` (a universally quantified Int, always >= 1) is mentioned
   inside types (`Int[n]`, `U(n)`), so the solver must never rename,
   substitute, or define it through an equality. *)
type var_qualifier =
  | VarBind
  | VarSize
  | VarConditioning
  | VarUniversal
  | VarProgram
  | VarExistential
[@@deriving eq, show { with_path = false }, ord]

type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

type annotated_identifier = {
  id : identifier;
  idx : int option;
  tau : annotated_var_type;
}
[@@deriving eq, show]

type 'a definitions = (identifier * 'a) list
[@@deriving eq, show { with_path = false }]

type variables_environment = annotated_var_type definitions

let get_basic_type (tau : var_type) : basic_var_type option =
  match tau with TBasic tau -> Some tau | TDistribution _ -> None

let first_type (tau : basic_var_type) : basic_var_type option =
  match tau with
  | TPair (tau1, _) -> Some tau1
  | TBoolean | TIntegerBounded _ | TInteger | TReal -> None

let second_type (tau : basic_var_type) : basic_var_type option =
  match tau with
  | TPair (_, tau2) -> Some tau2
  | TBoolean | TIntegerBounded _ | TInteger | TReal -> None

let is_pair_type (tau : basic_var_type) :
    (basic_var_type * basic_var_type) option =
  match tau with
  | TPair (tau1, tau2) -> Some (tau1, tau2)
  | TBoolean | TIntegerBounded _ | TInteger | TReal -> None

let get_identifier_idx : int option -> int = Option.value ~default:1

let get_distribution_output_type (tau : var_type) : basic_var_type option =
  match tau with TBasic _ -> None | TDistribution tau -> Some tau

let is_program_vartype (tau : annotated_var_type) : bool =
  equal_var_qualifier VarProgram tau.qualifier

let is_universal_vartype (tau : annotated_var_type) : bool =
  equal_var_qualifier VarUniversal tau.qualifier

let is_universal_variable (x : annotated_identifier) : bool =
  is_universal_vartype x.tau

let is_size_variable (x : annotated_identifier) : bool =
  equal_var_qualifier VarSize x.tau.qualifier

let size_vars_of_int_bound (b : int_bound) : identifier list =
  match b with BConst _ -> [] | BVar n -> [ n ]

let rec size_vars_of_basic_type (tau : basic_var_type) : identifier list =
  match tau with
  | TBoolean | TInteger | TReal -> []
  | TIntegerBounded b -> size_vars_of_int_bound b
  | TPair (tau1, tau2) ->
      size_vars_of_basic_type tau1 @ size_vars_of_basic_type tau2

let size_vars_of_var_type (tau : var_type) : identifier list =
  match tau with TBasic t | TDistribution t -> size_vars_of_basic_type t

let is_existential_vartype (tau : annotated_var_type) : bool =
  equal_var_qualifier VarExistential tau.qualifier

let is_existential_variable (x : annotated_identifier) : bool =
  is_existential_vartype x.tau

let is_bind_vartype (v : annotated_var_type) : bool =
  equal_var_qualifier VarBind v.qualifier

let is_bind_variable (x : annotated_identifier) : bool = is_bind_vartype x.tau

let is_condition_variable (x : annotated_identifier) =
  equal_var_qualifier VarConditioning x.tau.qualifier

let is_program_variable (context : annotated_var_type definitions)
    (id : identifier) : bool =
  match List.Assoc.find ~equal:equal_identifier context id with
  | Some { qualifier = VarProgram; _ } -> true
  | Some { qualifier = _; _ } -> false
  | None -> raise (Failure ("Unknown variable " ^ id))

let le_annotated_identifier_notype (x1 : annotated_identifier)
    (x2 : annotated_identifier) : bool =
  let cmp_id = String.compare x1.id x2.id in
  if Int.equal 0 cmp_id then Option.compare Int.compare x1.idx x2.idx <= 0
  else cmp_id < 0

let rec flatten_pair_types (tau : basic_var_type) : basic_var_type list =
  match tau with
  | TBoolean | TIntegerBounded _ | TInteger | TReal -> [ tau ]
  | TPair (tau1, tau2) -> flatten_pair_types tau1 @ flatten_pair_types tau2

(* Packing of a list of types into a type using right-associated pairs. *)
let rec pack_list_type (taus : basic_var_type list) : basic_var_type =
  match taus with
  | [] -> failwith "can't pack an empty list of types"
  | [ x ] -> x
  | x :: xs -> TPair (x, pack_list_type xs)

let rec is_same_type (tau1 : basic_var_type) (tau2 : basic_var_type) : bool =
  match (tau1, tau2) with
  | TBoolean, TBoolean -> true
  | TBoolean, _ -> false
  | TIntegerBounded _, TIntegerBounded _ -> true
  | TIntegerBounded _, TInteger -> true
  | TIntegerBounded _, _ -> false
  | TInteger, TIntegerBounded _ -> true
  | TInteger, TInteger -> true
  | TInteger, _ -> false
  | TReal, TReal -> true
  | TReal, _ -> false
  | TPair (tau11, tau12), TPair (tau21, tau22) ->
      (* TODO: ignore pairing nesting *)
      is_same_type tau11 tau21 && is_same_type tau12 tau22
  | TPair _, _ -> false

(** See the [.mli] for the contract. *)
let rec contains_type (outer : basic_var_type) (inner : basic_var_type) : bool =
  match (outer, inner) with
  | TBoolean, TBoolean -> true
  | TInteger, (TInteger | TIntegerBounded _) -> true
  | TIntegerBounded (BConst n), TIntegerBounded (BConst m) -> m <= n
  | TIntegerBounded (BVar a), TIntegerBounded (BVar b) -> equal_identifier a b
  | TIntegerBounded _, TIntegerBounded _ -> false
  | TReal, TReal -> true
  | TPair (outer1, outer2), TPair (inner1, inner2) ->
      contains_type outer1 inner1 && contains_type outer2 inner2
  | (TBoolean | TInteger | TIntegerBounded _ | TReal | TPair _), _ -> false

(** See the [.mli] for the contract. *)
let equal_annotated_identifier_upto_bounds (x : annotated_identifier)
    (y : annotated_identifier) : bool =
  equal_identifier x.id y.id
  && Option.equal Int.equal x.idx y.idx
  && equal_var_qualifier x.tau.qualifier y.tau.qualifier
  &&
  match (x.tau.var_type, y.tau.var_type) with
  | TBasic tau_x, TBasic tau_y | TDistribution tau_x, TDistribution tau_y ->
      is_same_type tau_x tau_y
  | (TBasic _ | TDistribution _), _ -> false
