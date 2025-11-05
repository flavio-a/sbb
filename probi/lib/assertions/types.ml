(** OCaml types to store the type of stuff appearing in assertions *)

type var_type = Syntax.var_type
type variables_types = (Syntax.identifier * var_type) list
type distribution_definitions = (Syntax.identifier * Syntax.distribution) list
type assertion_definitions = (Syntax.identifier * Syntax.assertion) list

type distribution_support = Boolean of (bool * bool) | IntegerB of int list | Integer | Real
