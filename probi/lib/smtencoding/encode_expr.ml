(** Utils to encode an Ir.Expr.typed_expr in the SMT

    This is {!Encode_expr_gen} instantiated at [Ir.Distribution.distribution],
    ie. with the handlers for the two expression forms that mention a
    distribution. *)

open Ir.Distribution
open Ir.Expr
open Encode_program_states
open Encode_distributions

let distr_encode_ops (ctx : Z3.context) :
    distribution Encode_expr_gen.encode_d_ops =
  {
    encode_d_eq = (fun mu1 mu2 -> encode_distributions_eq ctx mu1 mu2);
    encode_d_prob = (fun mu v -> probability_of_outcome ctx mu v);
  }

(** Returns an encoded value for the expression evaluated on state st.
    Identifiers are resolved using a function. *)
let encode_typed_expr (ctx : Z3.context)
    (resolve_id : Ir.Types.annotated_identifier -> encoded_value)
    (a : typed_expr) : encoded_value =
  Encode_expr_gen.encode_typed_expr ctx (distr_encode_ops ctx) resolve_id a

(** Returns an encoded value for the aexpr evaluated on state st (with given
    accessors) *)
let encode_typed_expr_accessors (ctx : Z3.context)
    (accessors : accessors_association) (a : typed_expr) : encoded_value =
  let resolver x = Base.Hashtbl.find_exn accessors x.Ir.Types.id in
  encode_typed_expr ctx resolver a
