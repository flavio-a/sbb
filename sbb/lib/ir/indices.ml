(** List of free variables in an assertion *)

open Expr
module IdxSet = Set.Make (Int)

type idx_set = IdxSet.t

open IdxSet

let rec indices_typed_expr (e : typed_expr) : idx_set =
  match e.expr with
  | Id { idx; _ } -> Types.get_identifier_idx idx |> singleton
  | ValI _ -> empty
  | ValB _ -> empty
  | ValR _ -> empty
  | Unop (_, a1) -> indices_typed_expr a1
  | Binop (_, a1, a2) -> union (indices_typed_expr a1) (indices_typed_expr a2)
  | TernaryOp (a1, a2, a3) ->
      union
        (union (indices_typed_expr a1) (indices_typed_expr a2))
        (indices_typed_expr a3)
  | DistributionEq _ -> empty
  | ProbOf _ -> empty
