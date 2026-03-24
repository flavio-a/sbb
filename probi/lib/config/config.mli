type t = {
  precise_solver_timeout : int;
  frame_inference_timeout : int;
  invert_functions_timeout : int;
  print_steps : bool;
  time_solver : bool;
  instantiation_max_size : int;
}

val init : t -> unit
val get : unit -> t
val term : (string * t) Cmdliner.Term.t
val pp : Format.formatter -> t -> unit
