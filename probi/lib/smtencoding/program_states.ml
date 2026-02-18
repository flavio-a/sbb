(* Description and utilities of SMT-solver states. *)

open Ir.Types
open Ir.Program_states
open Ir.Expr
open Base

type accessors_association = (identifier, Z3.Expr.expr) Hashtbl.t
type pair_names = { sort : string; fst : string; snd : string; mkpair : string }

let get_pair_names (sort1 : Z3.Sort.sort) (sort2 : Z3.Sort.sort) : pair_names =
  let wrap (name : string) : string =
    "#S_" ^ name ^ Z3.Sort.to_string sort1 ^ Z3.Sort.to_string sort2
  in
  {
    sort = wrap "Pair";
    fst = wrap "fst";
    snd = wrap "snd";
    mkpair = wrap "mkpair";
  }

(** Create the sort of pairs given the types to put in it

    TODO: polymorphic datatypes were added in the Ocaml bindings in z3-4.15.5
    but that's not yet on opam *)
let make_pair_sort (ctx : Z3.context) (sort1 : Z3.Sort.sort)
    (sort2 : Z3.Sort.sort) : Z3.Sort.sort =
  let pair_names = get_pair_names sort1 sort2 in
  let sort_symbol = Z3.Symbol.mk_string ctx pair_names.sort in
  let fst_symbol = Z3.Symbol.mk_string ctx pair_names.fst in
  let snd_symbol = Z3.Symbol.mk_string ctx pair_names.snd in
  Z3.Datatype.mk_sort ctx sort_symbol
    [
      Z3.Datatype.mk_constructor_s ctx pair_names.mkpair sort_symbol
        [ fst_symbol; snd_symbol ] [ Some sort1; Some sort2 ] [ 1; 1 ];
    ]

let rec mk_basic_sort (ctx : Z3.context) (tau : basic_var_type) : Z3.Sort.sort =
  match tau with
  | TBoolean -> Z3.Boolean.mk_sort ctx
  | TInteger -> Z3.Arithmetic.Integer.mk_sort ctx
  | TIntegerBounded _ -> Z3.Arithmetic.Integer.mk_sort ctx
  | TReal -> Z3.Arithmetic.Real.mk_sort ctx
  | TPair (tau1, tau2) ->
      let sort1 = mk_basic_sort ctx tau1 in
      let sort2 = mk_basic_sort ctx tau2 in
      make_pair_sort ctx sort1 sort2

let rec encode_program_value (ctx : Z3.context) (v : value) :
    Z3.Expr.expr * Z3.Sort.sort =
  match v with
  | BooleanV b -> (Z3.Boolean.mk_val ctx b, Z3.Boolean.mk_sort ctx)
  | IntegerV n ->
      ( Z3.Arithmetic.Integer.mk_numeral_i ctx n,
        Z3.Arithmetic.Integer.mk_sort ctx )
  | RealV x -> (Utils.mk_real_of_float ctx x, Z3.Arithmetic.Real.mk_sort ctx)
  | PairV (v1, v2) ->
      let e1, s1 = encode_program_value ctx v1 in
      let e2, s2 = encode_program_value ctx v2 in
      let pair_sort = make_pair_sort ctx s1 s2 in
      let mkpair = Z3.Datatype.get_constructors pair_sort |> List.hd_exn in
      (Z3.FuncDecl.apply mkpair [ e1; e2 ], pair_sort)

let get_variable_sort (ctx : Z3.context) (v_type : var_type) :
    Z3.Sort.sort option =
  match v_type with
  | TDistribution _ -> None
  | TBasic tau -> Some (mk_basic_sort ctx tau)

(** Returns a list of accessors (Z3 expr) to variables. Return an association
    identifier -> Z3 expression and a list of the expressions that make up the
    program state. [prefix] is added to program variables. *)
let make_vars_accessors ~(prefix : string) (ctx : Z3.context)
    (vars : variables_types) : accessors_association * Z3.Expr.expr list =
  let vars_with_sort =
    List.filter_map vars ~f:(fun (v, t) ->
        if Ir.Utils.is_distribution_type t.var_type then None
        else
          let is_program_var = Ir.Utils.is_program_variable_type t in
          let var_sort = get_variable_sort ctx t.var_type |> Option.value_exn in
          let var_name = if is_program_var then prefix ^ v else v in
          let var_expr = Z3.Expr.mk_const_s ctx var_name var_sort in
          Some (v, (var_sort, var_expr, is_program_var)))
  in
  let association =
    Hashtbl.of_alist_exn ~growth_allowed:false
      ~size:(List.length vars_with_sort)
      (module Base.String)
      vars_with_sort
    |> Hashtbl.map ~f:(fun (_, var_expr, _) -> var_expr)
  in
  ( association,
    List.filter_map vars_with_sort ~f:(fun (_, (_, expr, is_program_var)) ->
        Option.some_if is_program_var expr) )

(** Overwrites accessors to state variables in [accessors] taking them from
    [accessors_st_vars]. *)
let update_st_vars_accessors (vars : variables_types)
    (accessors : accessors_association)
    (accessors_st_vars : accessors_association) : accessors_association =
  Hashtbl.mapi accessors ~f:(fun ~key ~data ->
      if
        (* if key is a program variable *)
        equal_var_qualifier
          (List.Assoc.find_exn ~equal:equal_identifier vars key).qualifier
          VarProgram
      (* Use the existential accessor *)
      then Hashtbl.find_exn accessors_st_vars key
        (* Else forward the previous accessor *)
      else data)
