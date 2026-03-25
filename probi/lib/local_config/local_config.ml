(** Global solver configuration.

    Defaults are hardcoded in [defaults]. After CLI parsing, call
    [Local_config.init cfg] once in [main.ml] to set the global. Everywhere
    else, just read [Local_config.get ()].

    Generated with Claude Sonnet 4.6 *)

(* ------------------------------------------------------------------ *)
(* Config record & defaults                                             *)
(* ------------------------------------------------------------------ *)

type t = {
  precise_solver_timeout : int;
      (** Solver of precise assertions timeout (ms). *)
  frame_inference_timeout : int;
      (** Frame inference timeout (ms); 0 = disabled. *)
  invert_functions_timeout : int;
      (** Timeout to decide function invertibility (ms). *)
  print_steps : bool;  (** Log solver steps to console. *)
  time_solver : bool;  (** Enable solver timing. *)
  instantiation_max_size : int;
      (** Maximum size of the domain of conditional variables to instantiate. *)
}

let defaults =
  {
    precise_solver_timeout = 10000;
    frame_inference_timeout = 0;
    invert_functions_timeout = 1000;
    print_steps = true;
    time_solver = true;
    instantiation_max_size = 32;
  }

(* ------------------------------------------------------------------ *)
(* Global reference                                                     *)
(* ------------------------------------------------------------------ *)

let global : t ref = ref defaults

(** Initialise the global config. Call this exactly once, in [main.ml], after
    cmdliner has parsed the CLI arguments. *)
let init cfg = global := cfg

(** Read the current global config from anywhere in the codebase. *)
let get () = !global

(* ------------------------------------------------------------------ *)
(* Cmdliner term                                                        *)
(* ------------------------------------------------------------------ *)

open Cmdliner

let term =
  let input_file =
    let doc = "Path to the instance file to solve." in
    Arg.(required & pos 0 (some string) None & info [] ~docv:"FILE" ~doc)
  in
  let precise_solver_timeout =
    let doc = "Solver of precise assertions timeout (in milliseconds)." in
    Arg.(
      value
      & opt int defaults.precise_solver_timeout
      & info [ "timeout"; "t" ] ~docv:"MS" ~doc)
  in
  let frame_inference_timeout =
    let doc =
      "Timeout (in milliseconds) for frame inference. 0 disables frame \
       inference."
    in
    Arg.(
      value
      & opt int defaults.frame_inference_timeout
      & info [ "frame-inference-timeout" ] ~docv:"MS" ~doc)
  in
  let invert_functions_timeout =
    let doc =
      "Timeout (in milliseconds) to decide if a function is invertible."
    in
    Arg.(
      value
      & opt int defaults.invert_functions_timeout
      & info [ "invert-functions-timeout" ] ~docv:"MS" ~doc)
  in
  let print_steps =
    let doc = "Enable logging solver steps to console." in
    Arg.(
      value
      & opt bool defaults.print_steps
      & info [ "print-steps" ] ~docv:"BOOL" ~doc)
  in
  let time_solver =
    let doc = "Enable timing of the solver." in
    Arg.(
      value
      & opt bool defaults.time_solver
      & info [ "time-solver" ] ~docv:"BOOL" ~doc)
  in
  let instantiation_max_size =
    let doc =
      "Maximum size of the domain of conditional variables to instantiate."
    in
    Arg.(
      value
      & opt int defaults.instantiation_max_size
      & info [ "instantiation-max-size" ] ~docv:"MS" ~doc)
  in
  Term.(
    const
      (fun
        input_file
        precise_solver_timeout
        frame_inference_timeout
        invert_functions_timeout
        print_steps
        time_solver
        instantiation_max_size
      ->
        ( input_file,
          {
            precise_solver_timeout;
            frame_inference_timeout;
            invert_functions_timeout;
            print_steps;
            time_solver;
            instantiation_max_size;
          } ))
    $ input_file $ precise_solver_timeout $ frame_inference_timeout
    $ invert_functions_timeout $ print_steps $ time_solver
    $ instantiation_max_size)

(* ------------------------------------------------------------------ *)
(* Pretty-printer                                                       *)
(* ------------------------------------------------------------------ *)

let pp fmt t =
  Format.fprintf fmt
    "@[<v>z3_global_timeout        = %d ms@ frame_inference_timeout  = %d ms@ \
     invert_functions_timeout = %d ms@ print_steps              = %b@ \
     time_solver              = %b@ instantiation_max_size   = %d@ ]"
    t.precise_solver_timeout t.frame_inference_timeout
    t.invert_functions_timeout t.print_steps t.time_solver
    t.instantiation_max_size
