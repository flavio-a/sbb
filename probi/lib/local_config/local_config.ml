(** Global solver configuration.

    Defaults are hardcoded in [defaults]. After CLI parsing, call
    [Local_config.init cfg] once in [main.ml] to set the global. Everywhere
    else, just read [Local_config.get ()].

    Generated with Claude Sonnet 4.6 *)

(* ------------------------------------------------------------------ *)
(* Config record & defaults                                             *)
(* ------------------------------------------------------------------ *)

(** Where the push-forward match ("E matches E1 ~ mu1 when E = f(E1)", giving E
    the image distribution) is tried in the search.

    The rule can match a great many premise leaves, and matching is not the same
    as being on the way to a proof: it consumes the leaf whole. The two wirings
    differ in what happens when the match it picks turns out to be the wrong
    one, and this flag exists to compare them on the corpus. *)
type push_forward_mode =
  | PFOff  (** Not tried at all: the behaviour before the rule existed. *)
  | PFInline
      (** Tried inside [Match_distributions.find_matching_distr], as the last
          rule after syntactic equality and UNIF-TRANS. The first match found is
          committed to, like every other match. *)
  | PFBacktracking
      (** The default. Kept out of the normal match, and tried by a separate
          step in [Solver_search] that enumerates the possible push-forwards as
          alternative goals and backtracks over them. It only fires where the
          ordinary rules are stuck, so it costs time on the goals it explores
          but takes nothing away from the ones that already worked. *)

type t = {
  precise_solver_timeout : int;
      (** Solver of precise assertions timeout (ms). *)
  frame_inference_timeout : int;
      (** Frame inference timeout (ms); 0 = disabled. *)
  invert_functions_timeout : int;
      (** Timeout to decide function invertibility (ms).

          A budget the solver overruns is reported as "not invertible", so this
          is not only a performance knob: too small a value silently turns a
          provable goal into an unprovable one. [test-inputs/ot-unif] is the
          case that pins it -- its query needs appreciably more than 1s. *)
  invert_functions_symbolic_moduli : int list;
      (** Concrete moduli at which the inverse is searched when a size [n] is
          symbolic, before checking the candidate against [n] itself.

          Only a heuristic for finding candidates: soundness rests on the check.
          [{5, 7, 8}] did better than [{3, 4, 5}] on the hard non-invertible
          query [((c ? m1 : m0) + (vq ? x : r1)) % n], which [{3, 4, 5}] left
          [unknown] (rather than [unsat]) in 2 runs out of 8 (namings × seeds).
      *)
  print_steps : bool;  (** Log solver steps to console. *)
  print_var_idx : bool;
      (** Print the world index of program variables ([x{1}]) in expressions. *)
  time_solver : bool;  (** Enable solver timing. *)
  instantiation_max_size : int;
      (** Maximum size of the domain of conditional variables to instantiate. *)
  push_forward : push_forward_mode;
      (** Where to try matching a distribution through a function. *)
  z3_threads : int;
      (** Number of threads Z3 may use. 1 leaves Z3's parallel mode off.

          Parallel Z3 is nondeterministic: the same query can come back
          [SATISFIABLE] in one run and [UNKNOWN] at the timeout in the next,
          which turns a proved goal into a failed one from one run of the corpus
          to the next ([test-inputs/ot-unif] is the case that showed it). Hence
          off by default; the speed-up is opt-in. *)
}

let defaults =
  {
    precise_solver_timeout = 10000;
    frame_inference_timeout = 0;
    invert_functions_timeout = 3000;
    invert_functions_symbolic_moduli = [ 5; 7; 8 ];
    print_steps = true;
    print_var_idx = false;
    time_solver = true;
    instantiation_max_size = 32;
    push_forward = PFBacktracking;
    z3_threads = 1;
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
  let invert_functions_symbolic_moduli =
    let doc =
      "Concrete moduli at which the inverse of a function is searched when a \
       size is symbolic (comma-separated)."
    in
    Arg.(
      value
      & opt (list int) defaults.invert_functions_symbolic_moduli
      & info [ "invert-functions-symbolic-moduli" ] ~docv:"M,..." ~doc)
  in
  let print_steps =
    let doc = "Enable logging solver steps to console." in
    Arg.(
      value
      & opt bool defaults.print_steps
      & info [ "print-steps" ] ~docv:"BOOL" ~doc)
  in
  let print_var_idx =
    let doc =
      "Print the world index of program variables (the $(b,{i}) suffix) in \
       expressions."
    in
    Arg.(
      value
      & opt bool defaults.print_var_idx
      & info [ "print-var-idx" ] ~docv:"BOOL" ~doc)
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
  let push_forward =
    let doc =
      "Where to try matching a distribution through a function (push-forward): \
       $(b,off), $(b,inline) in the normal distribution match, or \
       $(b,backtracking) as a separate step in the search."
    in
    let modes =
      [ ("off", PFOff); ("inline", PFInline); ("backtracking", PFBacktracking) ]
    in
    Arg.(
      value
      & opt (enum modes) defaults.push_forward
      & info [ "push-forward" ] ~docv:"MODE" ~doc)
  in
  let z3_threads =
    let doc =
      "Number of threads Z3 may use. 1 keeps Z3's parallel mode off, which \
       makes results reproducible; more is faster but nondeterministic."
    in
    Arg.(
      value & opt int defaults.z3_threads & info [ "z3-threads" ] ~docv:"N" ~doc)
  in
  Term.(
    const
      (fun
        input_file
        precise_solver_timeout
        frame_inference_timeout
        invert_functions_timeout
        invert_functions_symbolic_moduli
        print_steps
        print_var_idx
        time_solver
        instantiation_max_size
        push_forward
        z3_threads
      ->
        ( input_file,
          {
            precise_solver_timeout;
            frame_inference_timeout;
            invert_functions_timeout;
            invert_functions_symbolic_moduli;
            print_steps;
            print_var_idx;
            time_solver;
            instantiation_max_size;
            push_forward;
            z3_threads;
          } ))
    $ input_file $ precise_solver_timeout $ frame_inference_timeout
    $ invert_functions_timeout $ invert_functions_symbolic_moduli $ print_steps
    $ print_var_idx $ time_solver $ instantiation_max_size $ push_forward
    $ z3_threads)

(* ------------------------------------------------------------------ *)
(* Pretty-printer                                                       *)
(* ------------------------------------------------------------------ *)

let string_of_push_forward_mode = function
  | PFOff -> "off"
  | PFInline -> "inline"
  | PFBacktracking -> "backtracking"

let pp fmt t =
  Format.fprintf fmt
    "@[<v>z3_global_timeout        = %d ms@ frame_inference_timeout  = %d ms@ \
     invert_functions_timeout = %d ms@ print_steps              = %b@ \
     print_var_idx            = %b@ time_solver              = %b@ \
     instantiation_max_size   = %d@ push_forward             = %s@ \
     z3_threads               = %d@ ]"
    t.precise_solver_timeout t.frame_inference_timeout
    t.invert_functions_timeout t.print_steps t.print_var_idx t.time_solver
    t.instantiation_max_size
    (string_of_push_forward_mode t.push_forward)
    t.z3_threads
