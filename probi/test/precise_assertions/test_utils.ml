(** Values used to define tests *)

open! Base
open Ast.Types
open Ast.Syntax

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

(** k<1> ~ flip *)
let kflip : assertion = Dist ((Id "k", 1), BernoulliF 0.5)

(** m<1> ~ Ber(p) *)
let mber : assertion = Dist ((Id "m", 1), BernoulliI "p")

(** m<1> ~ Ber(0.7) *)
let mber7 : assertion = Dist ((Id "m", 1), BernoulliF 0.7)

(** m<1> ~ flip *)
let mflip : assertion = Dist ((Id "m", 1), BernoulliF 0.5)

(** |(c = k ^ m)<1>| *)
let csure : assertion =
  Sure (Comparison (Equal, Id "c", Binop (Xor, Id "k", Id "m")), 1)

(** c<1> ~ flip *)
let cflip : assertion = Dist ((Id "c", 1), BernoulliF 0.5)

(** c<1> ~ Ber(0.6) *)
let cber6 : assertion = Dist ((Id "c", 1), BernoulliF 0.6)

(** |(k = m)<1>| *)
let kmequal : assertion = Sure (Comparison (Equal, Id "k", Id "m"), 1)

(** |(m = mv)<1>| *)
let mvequal : assertion = Sure (Comparison (Equal, Id "m", Id "mv"), 1)

(** \[(p = 0) \/ p = 1\] *)
let purep01 : assertion =
  Pure
    (BOr
       ( Comparison (Equal, Id "p", ValR 0.0),
         Comparison (Equal, Id "p", ValR 1.0) ))

let print = Stdio.print_string
let vars = Ir_of_ast.Types.convert_variables_types syntax_vars

let pspace_of_precise_assertion =
  Precise_assertions.Prob_space.probspace_of_precise_assertion ctx vars

let make_pspace p =
  p
  |> Ir_of_ast.Assertions.convert_assertion_exn vars []
  |> Precise_assertions.Make_precise_assertion.precise_assertion_of_assertion
  |> Or_error.ok_exn |> pspace_of_precise_assertion
