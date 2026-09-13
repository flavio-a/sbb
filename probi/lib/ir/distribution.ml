(* Internal representation (IR) for distributions *)

open Types
open Program_states
open Freevars
open Expr_gen
open Base
open Base.Or_error.Let_syntax

(* ========================================================================== *)
(* Helpers for the body of a Bind.

   They only touch [Expr_gen.pure_expr], which by construction contains no
   distribution -- that is what makes them expressible before [distribution] is
   even declared, and more generally what keeps this module acyclic. *)

(** Prints a [pure_expr] the way the distribution printers want it: just the
    expression, not ppx_deriving's record layout. *)
let show_bind_body (e : pure_expr) : string = show_expr pp_nothing e.expr

(** The annotation carried by the occurrences of binder [x] in body [e], or
    [None] when [x] does not occur (in which case the body is constant in [x]
    and every operation on the binder is a no-op). *)
let binder_annotation (x : identifier) (e : pure_expr) :
    annotated_identifier option =
  fv_annotated_pure_expr e |> List.find ~f:(fun y -> equal_identifier y.id x)

(** α-equivalence of two [Bind] bodies.

    Deliberately avoids [Freevars.fresh_name]: that bumps a global counter, and
    equality gets called all over the solver, so using it here would perturb the
    fresh names generated elsewhere. The witness below is derived only from the
    two bodies, so equality stays a pure function. *)
let equal_bind_bodies (x1 : identifier) (e1 : pure_expr) (x2 : identifier)
    (e2 : pure_expr) : bool =
  if equal_identifier x1 x2 then equal_pure_expr e1 e2
  else
    (* Rename both binders apart rather than one onto the other: renaming x2 to
       x1 would capture an occurrence of x1 that is free in e2. *)
    let taken = union (fv_pure_expr e1) (fv_pure_expr e2) in
    let rec pick (n : int) : identifier =
      let candidate = Printf.sprintf "!alpha%d" n in
      if mem taken candidate then pick (n + 1) else candidate
    in
    let z = pick 0 in
    equal_pure_expr
      (alpha_rename_pure_expr x1 z e1)
      (alpha_rename_pure_expr x2 z e2)

(* ========================================================================== *)

(* Distributions *)
type distribution =
  | BernoulliF of float [@printer fun fmt p -> fprintf fmt "Ber(%.2f)" p]
  | BernoulliI of annotated_identifier
      [@printer fun fmt x -> fprintf fmt "Ber(%s)" x.id]
  | Uniform of int [@printer fun fmt n -> fprintf fmt "U(%n)" n]
  | DeltaV of value [@printer fun fmt v -> fprintf fmt "ẟ(%s)" (show_value v)]
  | DeltaI of annotated_identifier
      [@printer fun fmt x -> fprintf fmt "ẟ(%s)" x.id]
  | IndepProd of distribution * distribution
      [@printer
        fun fmt (mu1, mu2) ->
          fprintf fmt "%s ⊗ %s" (show_distribution mu1) (show_distribution mu2)]
  | Marginal of distribution * int list
      [@printer
        fun fmt (mu, idx_list) ->
          fprintf fmt "marginal(%s)[%s]" (show_distribution mu)
            (List.map idx_list ~f:Int.to_string |> String.concat ~sep:", ")]
  (* [Bind (x, mu, e)]: the distribution of [e] when [x] is bound to the output
     of [mu], ie. the push-forward of [mu] along [fun x -> e]. [x] is bound
     here -- the only binder in this type. See the .mli, and build one with
     mk_bind. *)
  | Bind of identifier * distribution * pure_expr
      [@printer
        fun fmt (x, mu, e) ->
          fprintf fmt "(%s <- %s; %s)" x (show_distribution mu)
            (show_bind_body e)]
  | Id of annotated_identifier [@printer fun fmt d -> fprintf fmt "%s" d.id]
[@@deriving show { with_path = false }]

(** Equality of distributions, α-aware on [Bind].

    Hand-written rather than derived: ppx_deriving.eq takes [@equal] on a core
    type, not on a constructor, so an attribute on [Bind] is silently ignored
    and the derived equality compares binder names literally. Getting that wrong
    is invisible at the call sites -- [equal_distribution] backs
    [Steps_spec.C_cons], [simplify_expr]'s [DistributionEq] branch and
    [unify_distrs] -- so the whole function is spelled out here. *)
let rec equal_distribution (mu1 : distribution) (mu2 : distribution) : bool =
  match (mu1, mu2) with
  | BernoulliF p1, BernoulliF p2 -> Float.equal p1 p2
  | BernoulliI x1, BernoulliI x2 -> equal_annotated_identifier x1 x2
  | Uniform n1, Uniform n2 -> Int.equal n1 n2
  | DeltaV v1, DeltaV v2 -> equal_value v1 v2
  | DeltaI x1, DeltaI x2 -> equal_annotated_identifier x1 x2
  | IndepProd (a1, b1), IndepProd (a2, b2) ->
      equal_distribution a1 a2 && equal_distribution b1 b2
  | Marginal (m1, idx1), Marginal (m2, idx2) ->
      equal_distribution m1 m2 && List.equal Int.equal idx1 idx2
  | Bind (x1, m1, e1), Bind (x2, m2, e2) ->
      equal_distribution m1 m2 && equal_bind_bodies x1 e1 x2 e2
  | Id x1, Id x2 -> equal_annotated_identifier x1 x2
  | ( ( BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _
      | IndepProd _ | Marginal _ | Bind _ | Id _ ),
      _ ) ->
      false

type finite_distribution_support =
  | FSBoolean of (bool * bool)
  | FSInteger of int list
  | FSPair of finite_distribution_support * finite_distribution_support
[@@deriving eq]

type infinite_distribution_support = IntegerI | RealI [@@deriving eq]

type distribution_support =
  | Finite of finite_distribution_support
  | Infinite of infinite_distribution_support
[@@deriving eq]

(* Utility functions *)

let is_distribution_id (mu : distribution) : annotated_identifier option =
  match mu with Id x -> Some x | _ -> None

let rec flatten_finite_distribution_support (supp : finite_distribution_support)
    : finite_distribution_support list =
  match supp with
  | FSPair (supp1, supp2) ->
      flatten_finite_distribution_support supp1
      @ flatten_finite_distribution_support supp2
  | FSBoolean _ | FSInteger _ -> [ supp ]

let rec pack_list_finite_distribution_support
    (supps : finite_distribution_support list) : finite_distribution_support =
  match supps with
  | [] -> failwith "can't pack an empty list of supports"
  | [ x ] -> x
  | x :: xs -> FSPair (x, pack_list_finite_distribution_support xs)

(** The output type of a distribution. *)
let rec output_type_of_distribution (mu : distribution) : basic_var_type =
  match mu with
  | BernoulliF _ | BernoulliI _ -> TBoolean
  | Uniform n -> TIntegerBounded n
  | DeltaV v -> get_type v
  | DeltaI x ->
      get_basic_type x.tau.var_type
      |> Option.value_exn
           ~message:
             (Printf.sprintf
                "Trying to extract basic type from a distribution variable %s: \
                 %s (shouldn't happen if it typechecks)"
                x.id
                (show_annotated_var_type x.tau))
  | IndepProd (mu1, mu2) ->
      TPair (output_type_of_distribution mu1, output_type_of_distribution mu2)
  | Bind (_, _, e) -> e.tau
  | Marginal (mu, idx_list) ->
      let full_type = flatten_pair_types (output_type_of_distribution mu) in
      List.map idx_list ~f:(List.nth_exn full_type) |> pack_list_type
  | Id { tau; _ } ->
      get_distribution_output_type tau.var_type
      |> Option.value_exn
           ~message:
             (Printf.sprintf
                "Trying to extract output type from a non-distribution \
                 variable %s: %s (shouldn't happen if it typechecks)"
                (show_distribution mu)
                (show_annotated_var_type tau))

(** Support of a distribution type (best-effort over-approximation) *)
let support_of_distribution_type (tau : var_type) : distribution_support =
  match tau with
  | TDistribution TBoolean -> Finite (FSBoolean (true, true))
  | TDistribution (TIntegerBounded n) ->
      Finite (FSInteger (List.init n ~f:Fn.id))
  | TDistribution TInteger -> Infinite IntegerI
  | TDistribution TReal -> Infinite RealI
  | _ -> raise (Invalid_argument "This shouldn't happen if it typechecks")

(** Support of a finite distribution type (best-effort over-approximation) *)
let rec support_of_finite_distribution_type (tau : basic_var_type) :
    finite_distribution_support Or_error.t =
  match tau with
  | TBoolean -> return (FSBoolean (true, true))
  | TIntegerBounded n -> return (FSInteger (List.init n ~f:Fn.id))
  | TInteger | TReal ->
      Or_error.error_string "Distribution doesn't have (known) finite support"
  | TPair (tau1, tau2) ->
      let%bind supp1 = support_of_finite_distribution_type tau1 in
      let%bind supp2 = support_of_finite_distribution_type tau2 in
      return (FSPair (supp1, supp2))

(** Support of a delta *)
let rec support_of_delta (v : value) : finite_distribution_support =
  match v with
  | BooleanV b -> FSBoolean (not b, b)
  | IntegerV n -> FSInteger [ n ]
  | RealV _ -> failwith "can't have a delta of a real value"
  | PairV (v1, v2) -> FSPair (support_of_delta v1, support_of_delta v2)

(* These three only depend on finite_distribution_support, and are needed by
   support_of_finite_distribution's Bind case below. *)

(** Compute the size of a finite support. It is guaranteed that `size_support
    supp == List.length (all_support supp)` *)
let rec size_support (supp : finite_distribution_support) : int =
  match supp with
  | FSBoolean (f, t) -> List.filter [ f; t ] ~f:Fn.id |> List.length
  | FSInteger vs -> List.length vs
  | FSPair (supp1, supp2) -> size_support supp1 * size_support supp2

(** The list of all values in a finite distribution support *)
let rec all_support (supp : finite_distribution_support) :
    Program_states.value list =
  match supp with
  | FSBoolean (f, t) ->
      [
        Option.some_if f (Program_states.BooleanV false);
        Option.some_if t (Program_states.BooleanV true);
      ]
      |> List.concat_map ~f:Option.to_list
  | FSInteger vs -> List.map vs ~f:(fun v -> Program_states.IntegerV v)
  | FSPair (supp1, supp2) ->
      List.cartesian_product (all_support supp1) (all_support supp2)
      |> List.map ~f:(fun (v1, v2) -> PairV (v1, v2))

(** Gets n-th value in the support, as sorted in all_support. It is guaranteed
    that `nth_support supp i == List.nth_exn (all_support supp) i` *)
let nth_support (supp : finite_distribution_support) :
    int -> Program_states.value =
  List.nth_exn (all_support supp)

(** Evaluates the body of a [Bind] at one value of the bound variable.

    Returns [None] when the body cannot be reduced all the way to a value --
    either because it mentions free variables other than the binder, or because
    the substitution failed. Callers must treat [None] as "unknown", never as
    "impossible".

    [Expr_gen.replace_var_pure_expr] already ends in a simplification pass, so
    this evaluates as much as the expression simplifier can. *)
let subst_bind_body (x : identifier) (e : pure_expr) (v : value) :
    pure_expr Or_error.t =
  match binder_annotation x e with
  (* The binder does not occur: the body is constant in x. *)
  | None -> return (simplify_expr_pure e)
  | Some x_annot -> replace_var_pure_expr x_annot v e

let eval_bind_body (x : identifier) (e : pure_expr) (v : value) : value option =
  subst_bind_body x e v |> Result.ok |> Option.bind ~f:value_of_typed_expr

(** The support containing exactly the given values, or [None] when the shape
    cannot be expressed.

    CAVEAT: [FSPair] is a *product* of supports, so it cannot describe an
    arbitrary subset of a product type. A pair-typed set of values is therefore
    over-approximated coordinate-wise -- eg. [{(0,0); (1,1)}] widens to
    [{0,1} x {0,1}]. That is sound here (see {!support_of_finite_distribution}),
    just not tight. *)
let rec support_of_values (tau : basic_var_type) (vs : value list) :
    finite_distribution_support option =
  let open Option.Let_syntax in
  match tau with
  | TBoolean ->
      let has (b : bool) =
        List.exists vs ~f:(fun v ->
            match v with BooleanV b' -> Bool.equal b b' | _ -> false)
      in
      let all_boolv =
        List.for_all ~f:(fun v -> is_booleanv v |> Option.is_some) vs
      in
      Option.some_if all_boolv (FSBoolean (has false, has true))
  | TIntegerBounded _ | TInteger ->
      let ints =
        List.filter_map vs ~f:(function IntegerV n -> Some n | _ -> None)
      in
      if List.length ints <> List.length vs then None
      else return (FSInteger (List.dedup_and_sort ints ~compare:Int.compare))
  (* No FSReal to build. *)
  | TReal -> None
  | TPair (tau1, tau2) ->
      let split f =
        let projected = List.filter_map vs ~f in
        Option.some_if (List.length projected = List.length vs) projected
      in
      let%bind firsts =
        split (function PairV (v1, _) -> Some v1 | _ -> None)
      in
      let%bind seconds =
        split (function PairV (_, v2) -> Some v2 | _ -> None)
      in
      let%bind supp1 = support_of_values tau1 firsts in
      let%map supp2 = support_of_values tau2 seconds in
      FSPair (supp1, supp2)

(** Support of a finite distribution *)
let rec support_of_finite_distribution (mu : distribution) :
    finite_distribution_support Or_error.t =
  match mu with
  (* Ber(p) puts mass p on true, so false is in the support iff p < 1 and true
     iff p > 0 -- in that order, per FSBoolean's first-is-false convention. *)
  | BernoulliF p -> return (FSBoolean (Float.( < ) p 1.0, Float.( > ) p 0.0))
  | BernoulliI _ -> return (FSBoolean (true, true))
  | Uniform n -> return (FSInteger (List.init n ~f:Fn.id))
  | DeltaV v -> return (support_of_delta v)
  | DeltaI x ->
      (* TODO this may be too coarse, could bite us later *)
      let tau =
        get_basic_type x.tau.var_type
        |> Option.value_exn ~message:"Shouldn't happen if it typechecks"
      in
      support_of_finite_distribution_type tau
  | IndepProd (mu1, mu2) ->
      let%bind supp1 = support_of_finite_distribution mu1 in
      let%bind supp2 = support_of_finite_distribution mu2 in
      return (FSPair (supp1, supp2))
  | Bind (x, mu, e) ->
      (* Exact image when the body is closed in x, so that a Bind produced by a
         push-forward stays as tight as the distribution it came from. When the
         body mentions other free variables its image is not known statically,
         so fall back to the body's type.

         Over-approximating is sound only because probability_of_outcome
         answers 0 outside the image: the precise-assertion machinery already
         tolerates zero-probability atoms (Prob_space.mu_null_wrapper, the
         prob_null disjunct in Leaf_prob_space.has_model_constraint_dist). It
         does inflate size_support and hence the atom count of a prob_space,
         which is why the exact case is worth taking whenever it applies. *)
      let fallback () = support_of_finite_distribution_type e.tau in
      let exact =
        let open Option.Let_syntax in
        let%bind supp_mu = support_of_finite_distribution mu |> Result.ok in
        let%bind image =
          all_support supp_mu |> List.map ~f:(eval_bind_body x e) |> Option.all
        in
        support_of_values e.tau image >>| Or_error.return
      in
      Option.value_or_thunk exact ~default:fallback
  | Marginal (mu, idx_list) ->
      let%map all_supps =
        support_of_finite_distribution mu
        >>| flatten_finite_distribution_support
      in
      List.map ~f:(List.nth_exn all_supps) idx_list
      |> pack_list_finite_distribution_support
  | Id { tau; _ } -> (
      match tau.var_type with
      | TBasic _ -> raise (Failure "This shouldn't happen if it typechecks")
      | TDistribution t -> support_of_finite_distribution_type t)

let is_finite_support : distribution -> bool =
  Fn.compose Or_error.is_ok support_of_finite_distribution

(** Support of a distribution *)
let support_of_distribution (mu : distribution) : distribution_support =
  match mu with
  | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _ ->
      Finite (support_of_finite_distribution mu |> Or_error.ok_exn)
  | IndepProd (_mu1, _mu2) -> failwith "not implemented"
  | Marginal (_mu, _idx_list) -> failwith "not implemented"
  | Bind (_, _, e) -> (
      (* Coarse: the body's type bounds the image. The tight version, which
         actually evaluates the body, lives in support_of_finite_distribution --
         this function is the cheap-but-approximate one. *)
      match support_of_finite_distribution_type e.tau with
      | Ok supp -> Finite supp
      | Error e -> failwith (Error.to_string_hum e))
  | Id { tau; _ } -> support_of_distribution_type tau.var_type

let rec fv_distribution (mu : distribution) : var_set =
  match mu with
  | BernoulliF _ -> empty
  | BernoulliI x -> singleton x.id
  | DeltaI x -> singleton x.id
  | Uniform _ | DeltaV _ -> empty
  | IndepProd (mu1, mu2) -> union (fv_distribution mu1) (fv_distribution mu2)
  | Marginal (mu, _) -> fv_distribution mu
  | Bind (x, mu, e) -> union (fv_distribution mu) (remove (fv_pure_expr e) x)
  | Id x -> singleton x.id

let rec fv_annotated_distribution (mu : distribution) :
    annotated_identifier list =
  (* Assumes typechecking, so a var has always the same type *)
  let merge_vars var1 var2 =
    List.merge ~compare:(fun x1 x2 -> String.compare x1.id x2.id) var1 var2
    |> List.remove_consecutive_duplicates ~equal:(fun x1 x2 ->
        String.equal x1.id x2.id)
  in
  match mu with
  | BernoulliF _ -> []
  | BernoulliI x | Id x | DeltaI x -> [ x ]
  | Uniform _ | DeltaV _ -> []
  | IndepProd (mu1, mu2) ->
      merge_vars (fv_annotated_distribution mu1) (fv_annotated_distribution mu2)
  | Marginal (mu, _) -> fv_annotated_distribution mu
  | Bind (x, mu, e) ->
      let body_vars =
        fv_annotated_pure_expr e
        |> List.filter ~f:(fun y -> not (equal_identifier y.id x))
      in
      (* fv_annotated_pure_expr already returns a sorted, deduplicated list, so
         it can go straight into the merge. *)
      merge_vars (fv_annotated_distribution mu) body_vars

(** Gets the list of existential variables in a distribution. *)
let get_distr_evars (mu : distribution) : annotated_identifier list =
  fv_annotated_distribution mu |> List.filter ~f:is_existential_variable

(* Substitutions *)

(** Rewrites every occurrence of [oldx] with [f_var], whose result is named
    [newid], and every [Bind] body with [map_body]. The traversal shared by
    {!rename_var_distribution} and {!alpha_rename_distribution}. *)
let map_var_distribution (oldx : identifier) (newid : identifier)
    (f_var : annotated_identifier -> annotated_identifier)
    (map_body : pure_expr -> pure_expr) : distribution -> distribution =
  let rec go mu =
    match mu with
    | BernoulliI x ->
        BernoulliI (if equal_identifier x.id oldx then f_var x else x)
    | Id x -> Id (if equal_identifier x.id oldx then f_var x else x)
    | DeltaI x -> DeltaI (if equal_identifier x.id oldx then f_var x else x)
    | IndepProd (mu1, mu2) -> IndepProd (go mu1, go mu2)
    | Marginal (mu, idx_list) -> Marginal (go mu, idx_list)
    | Bind (x, mu, e) ->
        let mu' = go mu in
        if equal_identifier x oldx then
          (* oldx is shadowed by the binder: only mu is affected. *)
          Bind (x, mu', e)
        else if equal_identifier x newid then
          (* The binder would capture the incoming newid: move it out of the
             way first. *)
          let z =
            fresh_name ~prefix:x
              (union
                 (union (fv_distribution mu') (fv_pure_expr e))
                 (singleton newid))
          in
          Bind (z, mu', alpha_rename_pure_expr x z e |> map_body)
        else Bind (x, mu', map_body e)
    | BernoulliF _ | Uniform _ | DeltaV _ -> mu
  in
  go

let rename_var_distribution (oldx : identifier) (newx : annotated_identifier) :
    distribution -> distribution =
  map_var_distribution oldx newx.id (Fn.const newx)
    (rename_var_pure_expr oldx newx)

let alpha_rename_distribution (x : identifier) (z : identifier)
    (mu : distribution) : distribution =
  if equal_identifier x z then mu
  else
    map_var_distribution x z
      (fun y -> { y with id = z })
      (alpha_rename_pure_expr x z)
      mu

let replace_var_distribution (x : annotated_identifier) (v : value) :
    distribution -> distribution Or_error.t =
  let rec go mu =
    match mu with
    | BernoulliI y ->
        if equal_annotated_identifier x y then
          match v with
          | RealV v -> return (BernoulliF v)
          | _ -> failwith "Shouldn't happen if it typechecks"
        else return mu
    | Id y ->
        if equal_annotated_identifier x y then
          Or_error.error_string "Can't replace a distribution variable"
        else return mu
    | DeltaI y ->
        return (if equal_annotated_identifier x y then DeltaV v else mu)
    | IndepProd (mu1, mu2) ->
        let%bind mu1' = go mu1 in
        let%bind mu2' = go mu2 in
        return (IndepProd (mu1', mu2'))
    | Marginal (mu, idx_list) ->
        let%map mu' = go mu in
        Marginal (mu', idx_list)
    | Bind (y, mu, e) ->
        let%bind mu' = go mu in
        if equal_identifier y x.id then
          (* x is shadowed by the binder: only mu is affected. *)
          return (Bind (y, mu', e))
        else
          (* No capture to worry about: v is a closed value. *)
          let%map e' = replace_var_pure_expr x v e in
          Bind (y, mu', e')
    | BernoulliF _ | Uniform _ | DeltaV _ -> return mu
  in
  go

let replace_distr_distribution (x : annotated_identifier) (eta : distribution) :
    distribution -> distribution Or_error.t =
  let rec go (mu : distribution) =
    match mu with
    | BernoulliF _ | BernoulliI _ | Uniform _ | DeltaV _ | DeltaI _ -> return mu
    | IndepProd (mu1, mu2) ->
        let%bind mu1 = go mu1 in
        let%bind mu2 = go mu2 in
        IndepProd (mu1, mu2) |> return
    | Marginal (mu, idx_list) ->
        let%map mu' = go mu in
        Marginal (mu', idx_list)
    | Bind (y, mu, e) ->
        (* The body is distribution-free by construction, so there is nothing
           to replace in it. *)
        let%map mu' = go mu in
        Bind (y, mu', e)
    | Id y -> (if equal_annotated_identifier x y then eta else mu) |> return
  in
  go

(** See the [.mli] for the contract. *)
let mk_bind (x : identifier) (mu : distribution) (e : pure_expr) :
    distribution Or_error.t =
  let tau_out = output_type_of_distribution mu in
  let free_occurrences =
    fv_annotated_pure_expr e
    |> List.filter ~f:(fun y -> not (equal_identifier y.id x))
  in
  (* The binder is qualified VarBind and annotated with a type wide enough to
     hold mu's output.

     Checked over every occurrence rather than over fv_annotated_pure_expr,
     which deduplicates by name: two occurrences of x annotated differently
     would collapse into one there, and only the surviving annotation would be
     checked -- while substitution reaches occurrences one at a time.

     Containment rather than equality because that is what the rest of the
     module needs: subst_bind_body substitutes each value of supp(mu) for the
     binder, and replace_var_pure_expr bounds-checks it against the binder's
     annotation. A wider annotation is harmless; a narrower one makes that
     substitution fail. Insisting on the exact type would also reject the
     natural annotation for a Bind over a delta, whose output type is as narrow
     as the value it carries (get_type (IntegerV 5) is Int[6]). *)
  let%bind () =
    occurrences_expr x e
    |> List.map ~f:(fun y ->
        Result.ok_if_true
          (is_bind_variable y
          && Option.value_map (get_basic_type y.tau.var_type) ~default:false
               ~f:(fun tau_y -> contains_type tau_y tau_out))
          ~error:
            (Error.createf
               "Binder %s of a Bind over %s is annotated %s, expected a \
                VarBind of a type containing %s"
               x (show_distribution mu)
               (show_annotated_var_type y.tau)
               (show_basic_var_type tau_out)))
    |> Or_error.combine_errors_unit
  in
  (* No program variables in the body. A distribution's probabilities must not
     depend on the program state -- and concretely, Encode_distributions has no
     state accessors to encode one with (prob_measure is atom -> Z3.Expr.expr).
     Quantified variables are fine: they encode by bare name, which is how
     Encode_program_states.make_vars_accessors names them too. *)
  let%bind () =
    free_occurrences
    |> List.map ~f:(fun (y : annotated_identifier) ->
        Result.ok_if_true
          (not (is_program_vartype y.tau))
          ~error:
            (Error.createf
               "Body of a Bind mentions program variable %s; a distribution \
                cannot depend on the program state"
               y.id))
    |> Or_error.combine_errors_unit
  in
  (* Hygiene: simplify the expression. *)
  let e = simplify_expr_pure e in
  (* Hygiene: the binder must not shadow a free variable of mu. The binder
     itself is bound in e, so it only changes when mu mentions it. *)
  let z =
    fresh_name ~prefix:x
      (union (fv_distribution mu) (remove (fv_pure_expr e) x))
  in
  return (Bind (z, mu, alpha_rename_pure_expr x z e))
