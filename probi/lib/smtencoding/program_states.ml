(* Description and utilities of SMT-solver states. *)

open Base
open Assertions.Syntax
open Assertions.Types

(** Create the sort of States given variables_types *)
let make_state_sort (ctx : Z3.context) (vars : Assertions.Types.variables_types)
    : Z3.Sort.sort =
  let mk_string = Z3.Symbol.mk_string ctx in
  let state_vars =
    List.filter_map
      ~f:(fun (v, t) ->
        match t with
        | { universal = true; _ } -> None
        | { universal = false; var_type = Assertions.Syntax.Distribution _ } ->
            None
        | { universal = false; var_type = Assertions.Syntax.Basic Boolean } ->
            Some (v, Z3.Boolean.mk_sort ctx)
        | { universal = false; var_type = Assertions.Syntax.Basic Integer } ->
            Some (v, Z3.Arithmetic.Integer.mk_sort ctx)
        | { universal = false; var_type = Assertions.Syntax.Basic Real } ->
            Some (v, Z3.Arithmetic.Real.mk_sort ctx))
      vars
  in
  let state_symb = mk_string "State" in
  Z3.Datatype.mk_sort ctx state_symb
    [
      Z3.Datatype.mk_constructor_s ctx "mkstate" state_symb
        (List.map ~f:(Fn.compose mk_string fst) state_vars)
        (List.map ~f:(fun (_, t) -> Some t) state_vars)
        (List.map ~f:(Fn.const 1) state_vars);
    ]

type accessors_association = (identifier, Z3.FuncDecl.func_decl) Hashtbl.t

(** Given a state sort returns an association from variables to accessors *)
let get_accessors (state_sort : Z3.Sort.sort) : accessors_association =
  Z3.Datatype.get_accessors state_sort
  |> List.hd_exn
  |> Hashtbl.create_with_key_exn
       (module Base.String)
       ~get_key:(Fn.compose Z3.Symbol.get_string Z3.FuncDecl.get_name)
