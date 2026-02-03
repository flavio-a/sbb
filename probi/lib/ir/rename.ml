(** Utilities to replace a variable.

    Conventions:
    - "rename" functions replace a variable with another variables
    - "replace" functions replace a variable with a value (possibly failing if
      types mismatch) *)

open Expr
open Assertions
open Program_states
open Base
open Base.Or_error.Let_syntax

let rename_var_aexpr (oldx : identifier) (newx : annotated_identifier) :
    typed_aexpr -> typed_aexpr =
  let rec go a =
    match a.expr with
    | Id x ->
        let expr : aexpr =
          Id (if equal_identifier x.id oldx then newx else x)
        in
        { expr; tau = a.tau }
    | ValI _ | ValB _ | ValR _ -> a
    | Binop (op, a1, a2) -> { expr = Binop (op, go a1, go a2); tau = a.tau }
  in
  go

let rec replace_var_aexpr (x : annotated_identifier) (v : value)
    (a : typed_aexpr) : typed_aexpr Or_error.t =
  let r = replace_var_aexpr x v in
  match a.expr with
  | Id y ->
      if equal_annotated_identifier x y then
        match y.tau with
        | { var_type = TDistribution _; _ } ->
            Or_error.error_string "Can't replace a distribution variable"
        | { var_type = TBasic tau_y; qualifier = _ } -> (
            match (tau_y, v) with
            | TBoolean, BooleanV _ | TInteger, IntegerV _ | TReal, RealV _ ->
                return (Utils.typed_aexpr_of_value v)
            | _ -> Or_error.error_string "Type mismatch in replacement")
      else return a
  | ValI _ | ValB _ | ValR _ -> return a
  | Binop (op, a1, a2) ->
      r a1 >>= fun a1 ->
      r a2 >>= fun a2 -> return { expr = Binop (op, a1, a2); tau = a.tau }

let rec rename_var_bexpr (oldx : identifier) (newx : annotated_identifier)
    (b : bexpr) : bexpr =
  let ra = rename_var_aexpr oldx newx in
  let rb = rename_var_bexpr oldx newx in
  match b with
  | BTrue -> BTrue
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BNot b -> BNot (rb b)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)

let rec replace_var_bexpr (x : annotated_identifier) (v : value) (b : bexpr) :
    bexpr Or_error.t =
  let ra = replace_var_aexpr x v in
  let rb = replace_var_bexpr x v in
  match b with
  | BTrue -> return (BTrue : bexpr)
  | Comparison (op, a1, a2) ->
      ra a1 >>= fun a1 ->
      ra a2 >>= fun a2 -> return (Comparison (op, a1, a2) : bexpr)
  | BNot b -> rb b >>| fun b -> (BNot b : bexpr)
  | BAnd (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BAnd (b1, b2) : bexpr)
  | BOr (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BOr (b1, b2) : bexpr)

let rename_var_distribution (oldx : identifier) (newx : annotated_identifier)
    (mu : distribution) : distribution =
  match mu with
  | BernoulliI x -> BernoulliI (if equal_identifier x.id oldx then newx else x)
  | Id x -> Id (if equal_identifier x.id oldx then newx else x)
  | BernoulliF _ | Uniform _ -> mu

let replace_var_distribution (x : annotated_identifier) (v : value)
    (mu : distribution) : distribution Or_error.t =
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
  | BernoulliF _ | Uniform _ -> return mu

let rename_var_indexed_aexpr (oldx : identifier) (newx : annotated_identifier)
    ((a, i) : indexed_aexpr) : indexed_aexpr =
  (rename_var_aexpr oldx newx a, i)

let replace_var_indexed_aexpr (x : annotated_identifier) (v : value)
    ((a, i) : indexed_aexpr) : indexed_aexpr Or_error.t =
  replace_var_aexpr x v a >>| fun a -> (a, i)

let rec rename_var_indexed_bexpr (oldx : identifier)
    (newx : annotated_identifier) (bi : indexed_bexpr) : indexed_bexpr =
  let ra = rename_var_indexed_aexpr oldx newx in
  let rb = rename_var_indexed_bexpr oldx newx in
  match bi with
  | Comparison (op, a1, a2) -> Comparison (op, ra a1, ra a2)
  | BAnd (b1, b2) -> BAnd (rb b1, rb b2)
  | BOr (b1, b2) -> BOr (rb b1, rb b2)

let rec replace_var_indexed_bexpr (x : annotated_identifier) (v : value)
    (bi : indexed_bexpr) : indexed_bexpr Or_error.t =
  let ra = replace_var_indexed_aexpr x v in
  let rb = replace_var_indexed_bexpr x v in
  match bi with
  | Comparison (op, a1, a2) ->
      ra a1 >>= fun a1 ->
      ra a2 >>= fun a2 -> return (Comparison (op, a1, a2))
  | BAnd (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BAnd (b1, b2))
  | BOr (b1, b2) ->
      rb b1 >>= fun b1 ->
      rb b2 >>= fun b2 -> return (BOr (b1, b2))

(** Renaming of variables

    Caveats: (1) assertion names are never renamed (even if they match), only
    "regular" variables are (2) renaming doesn't go through named assertions,
    all names in separately defined assertions are free. For instance, renaming
    x to y in `(x ~ mu) * p` where `p := |(x = 0)<1>|` doesn't rename the x in
    p. *)
let rec rename_variable (oldx : identifier) (newx : annotated_identifier)
    (p : assertion) : assertion =
  let r = rename_variable oldx newx in
  Utils.assertion_of_assertion_tree
    (match p.p with
    | Id _ -> p.p
    | Pure b -> Pure (rename_var_bexpr oldx newx b)
    | And ps -> And (List.map ~f:r ps)
    | Star ps -> Star (List.map ~f:r ps)
    | Exist (x, tau, p) ->
        Exist (x, tau, if equal_identifier x oldx then p else r p)
    | Dist (ia, mu) ->
        Dist
          ( rename_var_indexed_aexpr oldx newx ia,
            rename_var_distribution oldx newx mu )
    | Sure (b, i) -> Sure (rename_var_bexpr oldx newx b, i)
    | Conditioning { eta; v; p; exprs } ->
        if equal_identifier v oldx then p.p
        else
          Conditioning
            {
              eta;
              v;
              p = r p;
              exprs = List.map ~f:(rename_var_indexed_aexpr oldx newx) exprs;
            }
    | Relational ib -> Relational (rename_var_indexed_bexpr oldx newx ib))

(** Instantiate a variable in assertion p with a value.

    Does not go through named assertions (see docs of rename_variable) *)
let instantiate_var_in_p (p : assertion) (x : annotated_identifier) (v : value)
    : assertion Or_error.t =
  let rec go (p : assertion) =
    (match p.p with
      | Id _ -> return p.p
      | Pure b -> replace_var_bexpr x v b >>| fun b -> Pure b
      | And ps -> List.map ~f:go ps |> Or_error.all >>| fun ps -> And ps
      | Star ps -> List.map ~f:go ps |> Or_error.all >>| fun ps -> Star ps
      | Exist (x, tau, p) -> go p >>| fun p -> Exist (x, tau, p)
      | Dist (ia, mu) ->
          replace_var_indexed_aexpr x v ia >>= fun ia ->
          replace_var_distribution x v mu >>| fun mu -> Dist (ia, mu)
      | Sure (b, i) -> replace_var_bexpr x v b >>| fun b -> Sure (b, i)
      | Conditioning { eta; v = v_cond; p; exprs } ->
          if equal_identifier v_cond x.id then return p.p
          else
            go p >>= fun p ->
            List.map ~f:(replace_var_indexed_aexpr x v) exprs |> Or_error.all
            >>| fun exprs -> Conditioning { eta; v = v_cond; p; exprs }
      | Relational ib ->
          replace_var_indexed_bexpr x v ib >>| fun ib -> Relational ib)
    >>| Utils.assertion_of_assertion_tree
  in
  go p
