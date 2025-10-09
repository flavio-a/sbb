(** OCaml types to store the type of stuff appearing in assertions *)

type var_type = Parsing.Ast.var_type
type variables_types = (Parsing.Ast.identifier * var_type) list
