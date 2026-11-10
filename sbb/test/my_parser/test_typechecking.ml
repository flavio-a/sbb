(** Tests typechecking in Ir_of_ast *)

open Ast.Types
open Ast.Syntax
open Input_fixtures
open Base
module Show = Test_common.Show

let print_or_error (v : 'a Or_error.t) : unit =
  Show.or_error ~prefix:"" ~ok:(fun _ -> "Successful!") v

(* Using an undefined variable *)
let%expect_test _ =
  typecheck_assertion [] (Dist ((Id "x", 1), BernoulliF 0.0)) |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable x is not defined in arithmetic expression")
    |}]

(* Ber(p) need p to be a real *)
let%expect_test _ =
  typecheck_assertion
    [ ("p", { var_type = Basic Boolean; qualifier = VarUniversal }) ]
    (Dist ((Id "p", 1), BernoulliI "p"))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p" "Variable p in Ber(p) should be a real variable")
    |}]

(* Distribution can't depend on a program variable *)
let%expect_test _ =
  typecheck_assertion
    [
      ("p", { var_type = Basic Real; qualifier = VarProgram });
      ("x", { var_type = Basic Boolean; qualifier = VarProgram });
    ]
    (Dist ((Id "x", 1), BernoulliI "p"))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Variable p has qualifier VarProgram, not allowed in this context")
    |}]

(* Variable must match the type of the distribution *)
let%expect_test _ =
  typecheck_assertion
    [ ("x", { var_type = Basic Integer; qualifier = VarProgram }) ]
    (Dist ((Id "x", 1), BernoulliF 0.5))
  |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "(x : Int) ~ (Ber(0.50) : Distr(Bool)), but they have different types")
    |}]

(* End-to-end: a chained ternary with comparison guards, resembling the
   tab-hash-unif pattern ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02), typechecks
   successfully. *)
let%expect_test _ =
  input_file
    ~vars:
      [
        "x0 : Int[4] @universal";
        "t00 : Int[32]";
        "t01 : Int[32]";
        "t02 : Int[32]";
        "t0x0 : Int[32]";
      ]
    "|(t0x0 = ((x0 = 0) ? t00 : (x0 = 1) ? t01 : t02)){1}|"
  |> typecheck_content |> print_or_error;
  [%expect {| Successful! |}]

(* End-to-end error case: the two branches of a ternary have different
   types. *)
let%expect_test _ =
  input_file
    ~vars:[ "x : Bool @universal"; "a : Int[4] @universal" ]
    "[x ? a : x]"
  |> typecheck_content |> print_or_error;
  [%expect
    {|
    ("Error in definition of p"
     "Sub-expressions have different types (Int[4] and Bool)")
    |}]

(* Symbolic sizes ([@size], [Int[n]], [U(n)]) *)

let size_target =
  "// test\n\
   n : Int @size\n\
   k : Int[n]\n\
   m : Int[n]\n\
   c : Int[n]\n\
   msgsampl : Distr(Int[n]) @universal\n\
   %\n\
   unif := U(n)\n\
   %\n\
   %\n\
   (m ~ msgsampl) * (k ~ unif) * |c = (k + m) % n|  |-  (m ~ msgsampl) * (c ~ \
   unif)\n"

(* The variables, the premise (which carries [n >= 1]) and the initial goal. *)
let%expect_test "symbolic size: target" =
  (match typecheck_content size_target with
  | Error e -> Show.line (Error.to_string_hum e)
  | Ok pf ->
      List.iter pf.variables_types ~f:(fun (x, tau) ->
          Show.line (x ^ " : " ^ Ir.Types.show_annotated_var_type tau));
      Show.line ("P: " ^ Ir.Assertions.show_assertion pf.p);
      Show.line ("Q: " ^ Ir.Assertions.show_assertion pf.q);
      Show.line
        (Solver.State_t.string_of_goal
           (Solver.Solver_interface.goal_of_parsed_file pf)));
  [%expect
    {|
    n : { Types.var_type = Int; qualifier = VarSize }
    k : { Types.var_type = Int[n]; qualifier = VarProgram }
    m : { Types.var_type = Int[n]; qualifier = VarProgram }
    c : { Types.var_type = Int[n]; qualifier = VarProgram }
    msgsampl : { Types.var_type = Distr(Int[n]); qualifier = VarUniversal }
    P: { p =
      (Star
         [{ p =
            (Star
               [{ p = (Dist ({ expr = m; tau = Int[n] }, msgsampl));
                  and_star_simplified = true; precise = true };
                 { p = (Dist ({ expr = k; tau = Int[n] }, U(n)));
                   and_star_simplified = true; precise = true };
                 { p = (Sure { expr = c = k + m % n; tau = Bool });
                   and_star_simplified = true; precise = true }
                 ]);
            and_star_simplified = true; precise = true };
           { p = (Pure { expr = n ≥ 1; tau = Bool });
             and_star_simplified = false; precise = true }
           ]);
      and_star_simplified = false; precise = true }
    Q: { p =
      (Star
         [{ p = (Dist ({ expr = m; tau = Int[n] }, msgsampl));
            and_star_simplified = true; precise = true };
           { p = (Dist ({ expr = c; tau = Int[n] }, U(n)));
             and_star_simplified = true; precise = true }
           ]);
      and_star_simplified = true; precise = true }
    Lambda:
      ∀ n : size
      ∀ msgsampl : Distr(Int[n])
    Gamma:

    P: m ~ msgsampl * k ~ U(n) * [(n ≥ 1)] * |(c = ((k + m) % n))|
    Q: m ~ msgsampl * c ~ U(n)
    |}]

let size_error ?(vars = []) (p : string) : unit =
  input_file ~vars p |> typecheck_content |> print_or_error

let%expect_test "symbolic size: undeclared" =
  size_error ~vars:[ "k : Int[n]" ] "[true]";
  [%expect
    {| Size n is not declared (a size must be declared with @size before the types that use it) |}]

let%expect_test "symbolic size: declared after use" =
  size_error ~vars:[ "k : Int[n]"; "n : Int @size" ] "[true]";
  [%expect
    {| Size n is not declared (a size must be declared with @size before the types that use it) |}]

let%expect_test "symbolic size: declared universal, not size" =
  size_error ~vars:[ "n : Int @universal"; "k : Int[n]" ] "[true]";
  [%expect {| Variable n is used as a size but not declared @size |}]

let%expect_test "symbolic size: size must be an Int" =
  size_error ~vars:[ "n : Bool @size" ] "[true]";
  [%expect {| Size variable n must be of type Int |}]

let%expect_test "symbolic size: U(m) with m not a size" =
  size_error ~vars:[ "m : Int"; "x : Int[4]" ] "(x ~ U(m))";
  [%expect
    {|
    ("Error in definition of p"
     "Variable m is used as a size but not declared @size")
    |}]

let%expect_test "symbolic size: existential binder type" =
  size_error ~vars:[ "n : Int @size" ] "E y : Int[n]. (y ~ U(n))";
  [%expect {| Successful! |}]

let%expect_test "symbolic size: existential binder type, undeclared size" =
  size_error "E y : Int[n]. [true]";
  [%expect
    {|
    ("Error in definition of p"
     "Size n is not declared (a size must be declared with @size before the types that use it)")
    |}]
