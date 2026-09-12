(** Functions to transform an assertion in a precise assertion. *)

open Ir.Freevars
open Ir.Distribution
open Ir.Assertions
open Precise_assertion
open Base
open Base.Result
open Base.Result.Let_syntax

(** Why an assertion could not be turned into a {!precise_assertion}. *)
type precise_encoding_failure =
  | Imprecise of Base.Error.t
      (** The assertion is not precise: an [And], an [Exist], a [Relational], or
          a conditioning with nothing partitioning it. *)
  | NotEncodable of Base.Error.t
      (** Precise, but out of reach of the encoding -- a distribution with no
          known finite support. *)
[@@deriving eq, show { with_path = false }]

(** Like [Base.Error.createf], but wraps the resulting error in an [Imprecise]
    failure. *)
let imprecise fmt =
  Printf.ksprintf (fun s -> Imprecise (Base.Error.of_string s) |> fail) fmt

(** Like [Base.Error.createf], but wraps the resulting error in a [NotEncodable]
    failure. *)
let not_encodable fmt =
  Printf.ksprintf (fun s -> NotEncodable (Base.Error.of_string s) |> fail) fmt

let error_of_precise_encoding_failure (e : precise_encoding_failure) :
    Base.Error.t =
  match e with
  | Imprecise e -> Base.Error.tag ~tag:"Not precise" e
  | NotEncodable e -> Base.Error.tag ~tag:"Precise but not encodable" e

let rec precise_assertion_of_assertion (p : assertion) :
    (precise_assertion, precise_encoding_failure) Result.t =
  match p.p with
  | Pure b -> { ps = [ PrecisePure b ]; conds = [] } |> return
  | Dist (ai, mu) ->
      if is_finite_support mu then
        { ps = [ PreciseDist (ai, mu) ]; conds = [] } |> return
      else
        not_encodable "Distribution %s doesn't have (known) finite support"
          (show_distribution mu)
  | Sure b -> { ps = [ PreciseSure b ]; conds = [] } |> return
  | Star ps ->
      let%map pps =
        ps |> List.map ~f:precise_assertion_of_assertion |> Result.all
      in
      (* rename bound variables on conds to avoid captures *)
      let fvs = union_list (List.map ~f:vars_precise_assertion pps) in
      let _, pps =
        List.fold_map pps ~init:fvs ~f:(fun fvs pp ->
            let pp' = rename_all_conds fvs pp in
            (union fvs (vars_precise_assertion pp'), pp'))
      in
      {
        ps = List.concat_map pps ~f:(fun pp -> pp.ps);
        conds = List.concat_map pps ~f:(fun pp -> pp.conds);
      }
  | Conditioning ({ eta; v; p } as cond) ->
      if not (is_finite_support eta) then not_encodable "Infinite conditioning"
      else if List.is_empty (partition_exprs cond) then
        imprecise "Imprecise conditioning"
      else
        let%map pp = precise_assertion_of_assertion p in
        { conds = (eta, v) :: pp.conds; ps = pp.ps }
  | And _ -> imprecise "And"
  | Exist _ -> imprecise "Exists"
  | Relational _ -> imprecise "Relational"

let assertion_of_precise_leaf (p : precise_assertion_leaf) : assertion =
  match p with
  | PrecisePure e -> Pure e |> aoat
  | PreciseSure e -> Sure e |> aoat
  | PreciseDist (e, mu) -> Dist (e, mu) |> aoat

let assertion_of_precise_assertion ({ conds; ps } : precise_assertion) :
    assertion =
  let ps = Star (List.map ps ~f:assertion_of_precise_leaf) |> aoat in
  if List.is_empty conds then ps
  else failwith "Precise conditioning back to assertion not implemented"
