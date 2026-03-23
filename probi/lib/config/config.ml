(** Global solver configuration.

    Defaults are hardcoded in [defaults]. After CLI parsing, call
    [Config.init cfg] once in [main.ml] to set the global. Everywhere else, just
    read [Config.get ()].

    Generated with Claude Sonnet 4.6 *)

(* ------------------------------------------------------------------ *)
(* Config record & defaults                                             *)
(* ------------------------------------------------------------------ *)

type t = {
  z3_global_timeout : int;  (** Global Z3 timeout (ms). *)
  frame_inference_timeout : int;
      (** Frame inference timeout (ms); 0 = disabled. *)
  invert_functions_timeout : int;
      (** Timeout to decide function invertibility (ms). *)
  print_steps : bool;  (** Log solver steps to console. *)
  time_solver : bool;  (** Enable solver timing. *)
}

let defaults =
  {
    z3_global_timeout = 10000;
    frame_inference_timeout = 0;
    invert_functions_timeout = 1000;
    print_steps = true;
    time_solver = true;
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
  let z3_global_timeout =
    let doc = "Global timeout (in milliseconds) for the Z3 solver." in
    Arg.(
      value
      & opt int defaults.z3_global_timeout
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
  Term.(
    const
      (fun
        input_file
        z3_global_timeout
        frame_inference_timeout
        invert_functions_timeout
        print_steps
        time_solver
      ->
        ( input_file,
          {
            z3_global_timeout;
            frame_inference_timeout;
            invert_functions_timeout;
            print_steps;
            time_solver;
          } ))
    $ input_file $ z3_global_timeout $ frame_inference_timeout
    $ invert_functions_timeout $ print_steps $ time_solver)

(* ------------------------------------------------------------------ *)
(* Pretty-printer                                                       *)
(* ------------------------------------------------------------------ *)

let pp fmt t =
  Format.fprintf fmt
    "@[<v>z3_global_timeout        = %d ms@ frame_inference_timeout  = %d ms@ \
     invert_functions_timeout = %d ms@ print_steps              = %b@ \
     time_solver              = %b@]"
    t.z3_global_timeout t.frame_inference_timeout t.invert_functions_timeout
    t.print_steps t.time_solver
