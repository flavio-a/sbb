(** Description of the internal representation of the solver's state *)

type identifier = Assertions.Syntax.identifier [@@deriving eq, show]

(* Expressions |E<i> = v| that partitions a conditioning. We only store the E<i>
   (v must be the conditioning variable) *)
type partition_expression = Assertions.Syntax.indexed_aexpr [@@deriving eq]

type assertion = { p : assertion_tree }
(** Decorated assertions *)

and decorated_conditioning = {
  eta : Assertions.Syntax.distribution;
  v : identifier;
  p : assertion;
  exprs : partition_expression list;
}

and assertion_tree =
  | Id of identifier
  | Pure of Assertions.Syntax.bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * Assertions.Syntax.var_type * assertion
  | Dist of Assertions.Syntax.indexed_aexpr * Assertions.Syntax.distribution
  | Sure of Assertions.Syntax.bexpr * int
  | Conditioning of decorated_conditioning
  | Relational of Assertions.Syntax.indexed_bexpr
[@@deriving eq]
