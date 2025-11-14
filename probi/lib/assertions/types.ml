(** OCaml types to store the type of stuff appearing in assertions *)

type var_type = Syntax.var_type
type annotated_var_type = {
  var_type: Syntax.var_type;
  universal: bool;
}
type variables_types = (Syntax.identifier * annotated_var_type) list
type distribution_definitions = (Syntax.identifier * Syntax.distribution) list
type assertion_definitions = (Syntax.identifier * Syntax.assertion) list

type distribution_support = Boolean of (bool * bool) | IntegerB of int list | Integer | Real
