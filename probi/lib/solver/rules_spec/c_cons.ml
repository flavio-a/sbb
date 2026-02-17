open Ir.Expr
open Ir.Assertions
open State_t
open Assertions_utils
open Base

(** C-CONS *)
let c_cons old_state : rule_output =
  let { p; q; gamma } = old_state in
  let untouched_output = ([ Goal old_state ], false) in
  (* Check that both p and q are conditioning with the same eta at top level *)
  match (is_conditioning p, is_conditioning q) with
  | None, _ | _, None -> untouched_output
  | ( Some { eta = etap; v = vp; p = p'; exprs = _exprsp },
      Some { eta = etaq; v = vq; p = q'; exprs = _exprsq } ) ->
      if not (equal_distribution etap etaq) then untouched_output
      else
        (* Apply the rule *)
        let tau_vp : annotated_var_type =
          {
            var_type = TBasic (Ir.Utils.output_type_of_distribution etap);
            qualifier = VarConditioning;
          }
        in
        let q'' =
          Ir.Rename.rename_variable vq { id = vp; tau = tau_vp; idx = None } q'
        in
        ( [
            UniversalD
              ( vp,
                Ir.Utils.support_of_distribution etap,
                Goal { gamma; p = p'; q = q'' } );
          ],
          true )
