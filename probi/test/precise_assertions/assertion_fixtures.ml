(** The assertions the tests in this directory are written against, and the two
    conversions that turn one into a precise assertion or a probability space.

    The named assertions below are the same handful of one-time-pad ingredients
    reused across every file here, written in surface syntax and converted
    through [Ir_of_ast] so that their annotations are the ones the solver would
    really build. *)

open Ast.Types
open Ast.Syntax
open! Base

let ctx = Z3.mk_context []

let syntax_vars : variables_types =
  [
    ("k", { var_type = Basic Boolean; qualifier = VarProgram });
    ("m", { var_type = Basic Boolean; qualifier = VarProgram });
    ("c", { var_type = Basic Boolean; qualifier = VarProgram });
    ("x", { var_type = Basic Integer; qualifier = VarProgram });
    ("y", { var_type = Basic Integer; qualifier = VarProgram });
    ("p", { var_type = Basic Real; qualifier = VarProbability });
    ("v", { var_type = Basic Integer; qualifier = VarUniversal });
  ]

let vars =
  Ir_of_ast.Types.convert_variables_types syntax_vars |> Or_error.ok_exn |> fst

let flip : distribution = BernoulliF 0.5

(** \e1 e2 -> [|(e1 = e2){1}|] *)
let sure_eq e1 e2 = Sure (Binop (Equal, e1, e2), 1)

(** \x y z -> [|(x = y ^ z){1}|] *)
let sure_xor x y z = Sure (Binop (Equal, Id x, Binop (Xor, Id y, Id z)), 1)

(** k<1> ~ flip *)
let kflip : assertion = Dist ((Id "k", 1), flip)

(** m<1> ~ Ber(p) *)
let mber : assertion = Dist ((Id "m", 1), BernoulliI "p")

(** m<1> ~ Ber(0.7) *)
let mber7 : assertion = Dist ((Id "m", 1), BernoulliF 0.7)

(** m<1> ~ flip *)
let mflip : assertion = Dist ((Id "m", 1), flip)

(** [|(c = k ^ m){1}|] *)
let csure : assertion = sure_xor "c" "k" "m"

(** c<1> ~ flip *)
let cflip : assertion = Dist ((Id "c", 1), flip)

(** c<1> ~ Ber(0.6) *)
let cber6 : assertion = Dist ((Id "c", 1), BernoulliF 0.6)

(** c<1> ~ Ber(1). Degenerate: its support holds only [true]. *)
let cber1 : assertion = Dist ((Id "c", 1), BernoulliF 1.0)

(** c<1> ~ Ber(0). Degenerate: its support holds only [false]. *)
let cber0 : assertion = Dist ((Id "c", 1), BernoulliF 0.0)

(** [|(c = true){1}|] *)
let csure_true : assertion = sure_eq (Id "c") (ValB true)

(** [|(c = false){1}|] *)
let csure_false : assertion = sure_eq (Id "c") (ValB false)

(** [|(k = m){1}|] *)
let kmequal : assertion = sure_eq (Id "k") (Id "m")

(** [|(m = mv){1}|] *)
let mvequal : assertion = sure_eq (Id "m") (Id "mv")

(** [[(p = 0) \/ p = 1]] *)
let purep01 : assertion =
  Pure
    (Binop (Or, Binop (Equal, Id "p", ValR 0.0), Binop (Equal, Id "p", ValR 1.0)))

(** [p * [0 <= p <= 1]]. [p] is a probability, so an assertion that quantifies
    over it is only interesting on the values it can actually take; without this
    the SMT solver is free to pick a model with, say, [p = 2]. *)
let with_prob_bounds (p : assertion) : assertion =
  Star
    [
      p;
      Pure
        (Binop
           ( And,
             Binop (GreaterOrEqual, Id "p", ValR 0.0),
             Binop (LessOrEqual, Id "p", ValR 1.0) ));
    ]

(** [Or_error.ok_exn] for a [precise_encoding_failure], so a test that trips
    over one says which assertion was rejected and why, rather than
    [Option.value_exn None]. *)
let ok_exn_precise
    (r :
      ( 'a,
        Precise_assertions.Make_precise_assertion.precise_encoding_failure )
      Result.t) : 'a =
  match r with
  | Ok x -> x
  | Error e ->
      Error.raise
        (Precise_assertions.Make_precise_assertion
         .error_of_precise_encoding_failure e)

let make_precise ?(vars = vars) (p : assertion) =
  p
  |> Ir_of_ast.Assertions.convert_assertion vars []
  |> Or_error.ok_exn
  |> Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion
  |> ok_exn_precise

(** The probability space of [p]. Pass [~prob_bounds:true] to conjoin
    {!with_prob_bounds} first. *)
let make_pspace ?(vars = vars) ?(prob_bounds = false) (p : assertion) =
  (if prob_bounds then with_prob_bounds p else p)
  |> make_precise ~vars
  |> Precise_assertions.Prob_space.probspace_of_precise_assertion ctx vars
