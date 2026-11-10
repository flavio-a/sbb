(** Where the push-forward match is tried in the search. See the [.ml] for what
    the three modes mean and why the choice is a flag. *)
type push_forward_mode = PFOff | PFInline | PFBacktracking

type t = {
  precise_solver_timeout : int;
  frame_inference_timeout : int;
  invert_functions_timeout : int;
  invert_functions_symbolic_moduli : int list;
      (** Concrete moduli the inverse is searched at when a size is symbolic. *)
  print_steps : bool;
  print_var_idx : bool;
      (** Print the world index of program variables ([x{1}]) in expressions. *)
  time_solver : bool;
  instantiation_max_size : int;
  push_forward : push_forward_mode;
  z3_threads : int;
      (** Threads Z3 may use; 1 keeps its (nondeterministic) parallel mode off.
      *)
}

val init : t -> unit
val get : unit -> t
val term : (string * t) Cmdliner.Term.t
val pp : Format.formatter -> t -> unit
