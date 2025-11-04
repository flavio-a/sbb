(** Description of the internal representation of the solver's state *)

type identifier = Assertions.Syntax.identifier

type assertion = { p : assertion_tree }
(** Decorated assertions *)

and assertion_tree =
  | Id of identifier
  | Pure of Assertions.Syntax.bexpr
  | And of assertion list
  | Star of assertion list
  | Exist of string * Assertions.Syntax.var_type * assertion
  | Dist of Assertions.Syntax.indexed_aexpr * Assertions.Syntax.distribution
  | Sure of Assertions.Syntax.bexpr * int
  | Conditioning of Assertions.Syntax.distribution * identifier * assertion
  | Relational of Assertions.Syntax.indexed_bexpr

let rec solver_of_syntax (p : Assertions.Syntax.assertion) : assertion =
  {
    p =
      (match p with
      | Id x -> Id x
      | Pure b -> Pure b
      | And ps -> And (List.map solver_of_syntax ps)
      | Star ps -> Star (List.map solver_of_syntax ps)
      | Exist (x, tau, p) -> Exist (x, tau, solver_of_syntax p)
      | Dist (ia, mu) -> Dist (ia, mu)
      | Sure (b, i) -> Sure (b, i)
      | Conditioning (mu, v, p) -> Conditioning (mu, v, solver_of_syntax p)
      | Relational ib -> Relational ib);
  }

let assertion_of_assertion_tree (p : assertion_tree) : assertion = { p }
