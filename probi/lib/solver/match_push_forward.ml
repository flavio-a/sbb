(** Matching a distribution through a function, via push-forward.

    From [e1 ~ µ1] owned in P and a goal expression [e] that is a function of
    [e1], concludes [e ~ Bind (x, µ1, f x)] -- the push-forward of [µ1] along
    [f]. See the [.mli] for the rule and its side conditions. *)

open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Smtencoding.Invert_functions
open Base
open Base.Option.Let_syntax

(** The rewrite map that lets an expression be read as a function of [e1].

    Every pair-structural subexpression of [e1] is paired with the projection of
    [x] that computes it: [e1] itself with [x], and, when [e1] is a literal
    pair, its two halves with [fst x] / [snd x], recursively.

    Ordered largest first, though {!Ir.Expr.replace_subexpressions} does not
    need it to be -- its traversal is top-down, so an outer match already wins
    over the inner ones it contains.

    The recursion follows [e1]'s syntax, not its type: a pair-*typed* [e1] that
    is not literally a [Binop (Comma, _, _)] (an opaque variable, say) has no
    halves to bind, and only [e1 ↦ x] is produced. The projections would be
    sound there too, but unnecessary -- an occurrence of [fst e1] in the target
    is rewritten to [fst x] by the traversal itself. *)
let rec projection_map (proj : typed_expr) (e1 : typed_expr) :
    (typed_expr * typed_expr) list =
  let here = [ (e1, proj) ] in
  match e1.expr with
  | Binop (Comma, a, b) ->
      let sub (op : expr_un_op) (tau : basic_var_type) : typed_expr =
        { expr = Unop (op, proj); tau }
      in
      here
      @ projection_map (sub First a.tau) a
      @ projection_map (sub Second b.tau) b
  | _ -> here

(** See the [.mli] for the contract. *)
let push_forward ~(require_injective : bool) (ctx : Z3.context)
    (e1 : typed_expr) (mu1 : distribution) (target : typed_expr) :
    distribution option =
  (* An identity push-forward is just the match by equality, which every caller
     has already tried; producing a Bind for it would only obscure the goal. *)
  let%bind () = Option.some_if (not (are_expr_equal e1 target)) () in
  (* The binder ranges over mu1's output. mk_bind wants it qualified VarBind
     and typed accordingly. *)
  let tau_x = output_type_of_distribution mu1 in
  (* A constant name rather than a counter draw, to improve caching. *)
  let x_prefix = "#x_pf" in
  let taken = union (fv_expr e1) (fv_expr target) in
  let x =
    if mem taken x_prefix then fresh_name ~prefix:x_prefix taken else x_prefix
  in
  let x_annotated =
    {
      id = x;
      idx = None;
      tau = { var_type = TBasic tau_x; qualifier = VarBind };
    }
  in
  let x_expr = { expr = Id x_annotated; tau = tau_x } in
  (* Read the target as a function of e1. *)
  let body, replaced =
    replace_subexpressions (projection_map x_expr e1) target
  in
  let%bind () = Option.some_if replaced () in
  (* Retype bottom-up: the projections introduce mu1's (possibly tighter)
     output type, and the body's own type is what ends up being the
     push-forward's output type. *)
  let body = recompute_types (simplify_expr body) in
  let%bind body = pure_of_typed_expr body in
  (* mk_bind is what enforces the rule's real side condition: no program
     variable may survive in the body, ie. f must not depend on any randomness
     besides e1. *)
  let%bind mu = mk_bind x mu1 body |> Result.ok in
  (* Through a conditioning, the push-forward additionally needs f injective,
     or the conditional over a fibre is a mixture. *)
  let%bind () =
    if not require_injective then return ()
    else
      let body_expr = typed_expr_of_pure body in
      let y_vec =
        fv_annotated_expr body_expr
        |> List.filter ~f:(fun y -> not (equal_identifier x y.id))
      in
      Option.some_if (is_injective ctx body_expr y_vec x_annotated) ()
  in
  return mu
