(** Values used to define tests *)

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

let print = Stdio.print_string

let pspace_of_precise_assertion =
  Precise_assertions.Prob_space.probspace_of_precise_assertion ctx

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

let make_precise_vars vars p =
  p
  |> Ir_of_ast.Assertions.convert_assertion vars []
  |> Or_error.ok_exn
  |> Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion
  |> ok_exn_precise

let make_pspace_vars vars p =
  make_precise_vars vars p |> pspace_of_precise_assertion vars

let make_pspace_p vars p =
  Star
    [
      p;
      Pure
        (Binop
           ( And,
             Binop (GreaterOrEqual, Id "p", ValR 0.0),
             Binop (LessOrEqual, Id "p", ValR 1.0) ));
    ]
  |> make_pspace_vars vars

let vars =
  Ir_of_ast.Types.convert_variables_types syntax_vars |> Or_error.ok_exn |> fst

let make_pspace = make_pspace_vars vars
