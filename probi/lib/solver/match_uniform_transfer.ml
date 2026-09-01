(** Matching of a uniform distribution through a function, via rule C-TRANS.

    - TODO more docs and rationale here
    - TODO add rule OWN-VAR-CHANGE to the pdf *)

open Ir.Types
open Ir.Freevars
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Smtencoding.Invert_functions
open Unifiers
open State_t
open Match_distributions
open Base
open Base.Option.Let_syntax

(* Checks that mu1 is uniform, returns the output type *)
let rec match_unif_transform_check_mu (mu : distribution) :
    basic_var_type option =
  match mu with
  | BernoulliF 0.5 -> return TBoolean
  | BernoulliF _ -> None
  | BernoulliI _ -> None (* TODO approximation *)
  | Uniform n -> return (TIntegerBounded n)
  | DeltaV _ -> None (* TODO approximation *)
  | DeltaI _ -> None (* TODO approximation *)
  | IndepProd (mu1, mu2) ->
      (* The independent product is uniform iff both mu1 and mu2 are *)
      let%bind tau_1 = match_unif_transform_check_mu mu1 in
      let%bind tau_2 = match_unif_transform_check_mu mu2 in
      return (TPair (tau_1, tau_2))
  | Marginal (_mu, _idx_list) -> None (* TODO not supported yet *)
  | Id _ -> None (* TODO approximation *)

(** Check if P entails "determinization" of all variables in y_vex.

    A variable [y] is determinizable in P if
    - [y] is already deterministic (ie. quantified)
    - P entails ownership of [y] and is precise *)
let match_unif_transform_check_determinism (lambda : quantified_identifier list)
    (_gamma : typed_expr list) (p : assertion)
    (y_vex : annotated_identifier list) : unit option =
  let lambda_vars = List.map lambda ~f:to_identifier in
  let is_quantified x = List.mem ~equal:equal_identifier lambda_vars x.id in
  let match_own_in_p (x : annotated_identifier) : bool =
    let tau_x = get_basic_type x.tau.var_type |> Option.value_exn in
    let mux_name =
      fresh_name ~prefix:"!mux" (union (of_list lambda_vars) (fv p))
    in
    let mux : distribution =
      Id
        {
          id = mux_name;
          idx = None;
          tau = { var_type = TDistribution tau_x; qualifier = VarExistential };
        }
    in
    let x : typed_expr = { expr = Id x; tau = tau_x } in
    find_matching_distr_equality
      ~matches:(fun e1 _ -> are_expr_equal x e1)
      ~evar_split_budget:1 p x mux
    |> Option.is_some
  in
  let is_deterministic =
    if p.precise then fun x -> is_quantified x || match_own_in_p x
    else fun x -> is_quantified x
  in
  List.for_all y_vex ~f:is_deterministic |> Fn.flip Option.some_if ()

(* Doesn't get y_vec because it also needs types of variables, so it extracts them directly from e1' *)
let match_unif_transform_check_f_inv (ctx : Z3.context) (e1' : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) : unit option
    =
  Option.some_if (is_invertible ctx e1' y_vec x) ()

(** Matches expressions through C-TRANS, that is, it tries to apply an
    invertible function to e2 to match e1 when e1 is distributed uniformly.

    In other words, it matches [e2] if
    - [e2 = f(e1)] for some invertible f, and
    - [e1 ~ U(n)] *)
let match_uniform_transform ~match_precise:_a (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e1 : typed_expr) (mu1 : distribution) (e2 : typed_expr) :
    bool =
  ((* mu1 must be uniform *)
   let%bind tau_mu1 = match_unif_transform_check_mu mu1 in
   (* Printf.sprintf "match_unif_transform %s ~ %s \n %s" (show_typed_expr e1)
     (show_distribution mu1) (show_typed_expr e2)
   |> Stdlib.print_endline; *)
   (* e1 and e2 must have the same type *)
   let%bind () = Option.some_if (is_same_type e1.tau e2.tau) () in
   (* e1 must appear as a subexpression of e2 *)
   let fv_e2 = fv_expr e2 in
   let e1_prefix = "#x_inv" in
   let e1_name =
     if mem fv_e2 e1_prefix then e1_prefix
     else fresh_name ~prefix:e1_prefix fv_e2
   in
   let e1_var =
     {
       id = e1_name;
       idx = None;
       tau = { var_type = TBasic tau_mu1; qualifier = VarUniversal };
     }
   in
   let%bind e2' = replace_subexpression e1 e1_var e2 in
   (* Printf.sprintf "identified %s" (show_typed_expr e2') |> Stdlib.print_endline; *)
   (* The Y vector is made of all free variables in e2' except e1_name *)
   let y_vec =
     fv_annotated_expr e2'
     |> List.filter ~f:(fun y -> not (equal_identifier e1_name y.id))
   in
   (* P entails ownership of all variables in y_vec *)
   let%bind () = match_unif_transform_check_determinism lambda gamma p y_vec in
   (* e2' defines a function invertible in e1_name, for every value of y_vec *)
   let%bind () = match_unif_transform_check_f_inv ctx e2' y_vec e1_var in
   (* Printf.sprintf "matched!" |> Stdlib.print_endline; *)
   return ())
  |> Option.is_some

(** Looks for something that can play the role of [e ~ mu] from the goal. Tries,
    in order (from cheapest to most expensive):
    + [e] is a constant expression (see {!constant_expr_distribution}): no
      search in [p] is needed, and nothing is consumed from it.
    + direct syntactic equality with some [e1 ~ mu1] in [p].
    + the UNIF-TRANS rule: [e] matches [e1 ~ mu1] in [p] when [mu1] is uniform
      and [e] is an invertible function of [e1].

    Arguments:
    - [ctx] is the Z3 context, needed by UNIF-TRANS to check invertibility.
    - [lambda] is Λ, the goal's list of quantified identifiers (order matters);
      used both to recognize constant expressions and to reject unifiers that
      would depend on a variable quantified after the existential they
      instantiate.
    - [gamma] is Γ, the pure/sure context, used by UNIF-TRANS to check that the
      variables an invertible function depends on are already determined.
    - [p] is the premise P to search.
    - [e] and [mu] are the expression and distribution from the goal [e ~ mu].

    Returns [None] if no match is found, or if every candidate's unifiers fail
    the [lambda]-dependency check. Otherwise, returns:
    - the matching piece of [p], either a [Dist] leaf or a [Conditioning] whose
      list of expressions contains a match for [e] (wrapped as a [distr_match])
      -- in the constant-expression case, a [DMDist (e, mu_e)] is implicitly
      created in [p] as a sure-assertion and then via SURE-UNIT;
    - the rest of [p]'s *-conjuncts, ie. everything not used in the match;
    - the [unifier list] needed to instantiate existential variables so that the
      match holds. *)
let find_matching_distr ~(match_precise : bool) (ctx : Z3.context)
    (lambda : quantified_identifier list) (gamma : typed_expr list)
    (p : assertion) (e : typed_expr) (mu : distribution) :
    (distr_match * assertion list * unifier list) option =
  (* Printf.sprintf "looking for a match for %s ~ %s" (show_typed_expr e)
    (show_distribution mu)
  |> Stdlib.print_endline; *)
  let constant_match =
    let%bind mu_e = constant_expr_distribution lambda e in
    let%bind unifiers = unify_distrs mu_e mu in
    checks_all_unifiers_deps lambda (DMDist (e, mu_e), [ p ], unifiers)
  in
  match constant_match with
  | Some _ -> constant_match
  | None ->
      find_matching_distr_equality
        ~matches:(fun e1 mu1 ->
          are_expr_equal e1 e
          || match_uniform_transform ~match_precise ctx lambda gamma p e1 mu1 e)
        ~evar_split_budget:1 p e mu
      >>= checks_all_unifiers_deps lambda
