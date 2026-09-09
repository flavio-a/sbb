open Ir.Types
open Ir.Program_states
open Base

let line : string -> unit = Stdlib.print_endline
let str : string -> unit = Stdlib.print_string
let bool (b : bool) : unit = Bool.to_string b |> line
let expr (e : Ir.Expr.typed_expr) : unit = Ir.Expr.show_expr e.expr |> line

let distribution (mu : Ir.Distribution.distribution) : unit =
  Ir.Distribution.show_distribution mu |> line

let basic_var_type (tau : basic_var_type) : unit =
  show_basic_var_type tau |> line

let option ?(none = "None") (f : 'a -> string) (x : 'a option) : unit =
  Option.value_map x ~default:none ~f |> line

let or_error ?(prefix = "Error: ") ~(ok : 'a -> string) (r : 'a Or_error.t) :
    unit =
  (match r with Ok x -> ok x | Error e -> prefix ^ Error.to_string_hum e)
  |> line

let support (mu : Ir.Distribution.distribution) : unit =
  Ir.Distribution.support_of_finite_distribution mu
  |> or_error ~ok:(fun supp ->
      Ir.Distribution.all_support supp
      |> List.map ~f:show_value |> String.concat ~sep:", ")

let fv (vars : Ir.Freevars.var_set) : unit =
  Set.to_list vars |> String.concat ~sep:", " |> line
