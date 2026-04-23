open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open State_t
open Normalizing_steps_t
open Base
open Base.Option.Let_syntax

let some_intersection ~(equal : 'a -> 'a -> bool) (xs : 'a list) (ys : 'a list)
    : bool =
  List.exists xs ~f:(fun x -> List.exists ys ~f:(equal x))

let expr_common = some_intersection ~equal:equal_typed_expr

let c_cons_inner ~(only_invertible : bool)
    ({ prog_vars; lambda; gamma; p; q } : goal) : goal option =
  (* Check that both p and q are conditioning with the same eta at top level *)
  let%bind { eta; v; p = p'; exprs = exprsp } = is_conditioning p in
  let%bind { eta = etaq; v = vq; p = q'; exprs = exprsq } = is_conditioning q in
  (* Check same distribution *)
  let%bind _ = Option.some_if (equal_distribution eta etaq) () in
  (* If "only_invertible" looks for an expression in the intersection *)
  let%bind _ =
    Option.some_if ((not only_invertible) || expr_common exprsp exprsq) ()
  in
  (* Apply the rule *)
  let tau_v : annotated_var_type =
    {
      var_type = TBasic (output_type_of_distribution eta);
      qualifier = VarConditioning;
    }
  in
  let q'' = rename_variable vq { id = v; tau = tau_v; idx = None } q' in
  let lambda' = lambda @ [ QIConditioning (v, eta) ] in
  return { prog_vars; lambda = lambda'; gamma; p = p'; q = q'' }

(** C-CONS.

    The first parameter decides whether it looks for the same expression in P
    and Q *)
let c_cons ~(only_invertible : bool) =
  fire_of_partial ~f:(c_cons_inner ~only_invertible)
