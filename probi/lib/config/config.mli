type t = {
  z3_global_timeout : int;
  frame_inference_timeout : int;
  invert_functions_timeout : int;
  print_steps : bool;
  time_solver : bool;
}

(* val defaults : t
val global : t ref *)
val init : t -> unit
val get : unit -> t
val term : (string * t) Cmdliner.Term.t
val pp : Format.formatter -> t -> unit
