(** OCaml types to store the type of stuff appearing in assertions *)

open Syntax
open Base

type syntax_basic_type = Syntax.syntax_basic_type
type syntax_type = Syntax.syntax_type

type syntax_qualifier = VarProgram | VarUniversal | VarProbability | VarSize
[@@deriving eq, show]

type annotated_var_type = {
  var_type : syntax_type;
  qualifier : syntax_qualifier;
}
[@@deriving eq, show]

type variables_types = (identifier, annotated_var_type) List.Assoc.t
type distribution_definitions = (identifier, distribution) List.Assoc.t
type assertion_definitions = (identifier, assertion) List.Assoc.t
