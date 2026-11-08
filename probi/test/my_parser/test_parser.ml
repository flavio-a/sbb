(** Tests for the merged [expr] grammar: arithmetic and boolean sub-expressions
    (comparisons, /\, \/, ternary, arithmetic) now nest arbitrarily, matching
    what [Ir.Expr.expr] already supported. Each test parses a minimal full input
    file and inspects the raw AST for [p] (before typechecking), so these are
    purely about parsing/precedence, not about whether the resulting assertion
    typechecks. *)

open Ast.Syntax
open Base
open Input_fixtures
module Show = Test_common.Show

let vars =
  List.map [ "x"; "a"; "b"; "c"; "d"; "e"; "m"; "r0"; "r1" ] ~f:(fun v ->
      v ^ " : Int[4]")

let check (p_src : string) (expected : assertion) : unit =
  let got = parse_p (input_file ~vars p_src) in
  Show.line (if equal_assertion got expected then "ok" else "mismatch")

let check_parse_error (p_src : string) : unit =
  match parse_p (input_file ~vars p_src) with
  | _ -> Show.line "unexpected success"
  | exception My_parser.File_parser.Error -> Show.line "parse error"

(* Boolean expression (comparison) used as a ternary guard.  *)
let%expect_test _ =
  check "[(x = 2) ? a : b]"
    (Pure (TernaryOp (Binop (Equal, Id "x", ValI 2), Id "a", Id "b")));
  [%expect {| ok |}]

(* Chained ternary is right-associative. *)
let%expect_test _ =
  check "[(x = 0) ? a : (x = 1) ? b : c]"
    (Pure
       (TernaryOp
          ( Binop (Equal, Id "x", ValI 0),
            Id "a",
            TernaryOp (Binop (Equal, Id "x", ValI 1), Id "b", Id "c") )));
  [%expect {| ok |}]

(* Mixed arithmetic/boolean nesting: a comparison and an arithmetic
   comparison combined with /\. *)
let%expect_test _ =
  check "[(a + b = c) /\\ (d < e)]"
    (Pure
       (Binop
          ( And,
            Binop (Equal, Binop (Plus, Id "a", Id "b"), Id "c"),
            Binop (LessThan, Id "d", Id "e") )));
  [%expect {| ok |}]

(* Ternary binds tighter than every other operator (matching the historical
   aexpr-only grammar, and required by existing test-inputs such as
   ot-indep's `m0 + e ? r1 : r0`, meaning `m0 + (e ? r1 : r0)`). *)
let%expect_test _ =
  check "[m = a + e ? r1 : r0]"
    (Pure
       (Binop
          ( Equal,
            Id "m",
            Binop (Plus, Id "a", TernaryOp (Id "e", Id "r1", Id "r0")) )));
  [%expect {| ok |}]

(* XOR and MOD bind tighter than comparisons, so `c = k ^ m` and
   `c = k % 2` parse with the arithmetic/boolean op grouped on the RHS of
   the comparison -- matching every existing test-input that writes this
   pattern (e.g. `e = c ^ d`). *)
let%expect_test _ =
  check "[c = a ^ m]"
    (Pure (Binop (Equal, Id "c", Binop (Xor, Id "a", Id "m"))));
  [%expect {| ok |}]

let%expect_test _ =
  check "[c = a % 2]"
    (Pure (Binop (Equal, Id "c", Binop (Mod, Id "a", ValI 2))));
  [%expect {| ok |}]

(* marginals(...) equality still parses to MarginalEq. *)
let%expect_test _ =
  check "[marginals(U(4))[0] = U(4)]"
    (Pure (MarginalEq (Uniform (BConst 4), [ 0 ], Uniform (BConst 4))));
  [%expect {| ok |}]

(* A malformed expression is still rejected. *)
let%expect_test _ =
  check_parse_error "[(x = ]";
  [%expect {| parse error |}]

(* World indices `{i}` are optional and default to 1: on a `Sure`, on a
   `Dist`, on `own`, and on both operands of a relational comparison. Explicit
   indices keep working. *)
let%expect_test _ =
  check "|x = a|" (Sure (Binop (Equal, Id "x", Id "a"), 1));
  check "|x = a{1}|" (Sure (Binop (Equal, Id "x", Id "a"), 1));
  check "|(x = a){2}|" (Sure (Binop (Equal, Id "x", Id "a"), 2));
  [%expect {|
    ok
    ok
    ok
    |}]

let%expect_test _ =
  check "(x ~ U(4))" (Dist ((Id "x", 1), Uniform (BConst 4)));
  check "(x{2} ~ U(4))" (Dist ((Id "x", 2), Uniform (BConst 4)));
  check "((x + a) ~ U(4))"
    (Dist ((Binop (Plus, Id "x", Id "a"), 1), Uniform (BConst 4)));
  [%expect {|
    ok
    ok
    ok
    |}]

let%expect_test _ =
  check "own(x)" (Own (Id "x", 1));
  check "own(x{2})" (Own (Id "x", 2));
  [%expect {|
    ok
    ok
    |}]

(* In a relational assertion an unindexed comparison is the cross-world one
   (see the NO_INDEX comment in basic_parser.mly), so indices can be omitted
   on either side, and arithmetic still groups under the comparison. *)
let%expect_test _ =
  check "|_ x = a _|"
    (Relational (Comparison (Equal, (Id "x", 1), (Id "a", 1))));
  check "|_ x = a{2} _|"
    (Relational (Comparison (Equal, (Id "x", 1), (Id "a", 2))));
  check "|_ x{1} = a{2} _|"
    (Relational (Comparison (Equal, (Id "x", 1), (Id "a", 2))));
  check "|_ x + 1 = a{2} _|"
    (Relational
       (Comparison (Equal, (Binop (Plus, Id "x", ValI 1), 1), (Id "a", 2))));
  check "|_ x = a /\\ b{1} < c{2} _|"
    (Relational
       (BAnd
          ( Comparison (Equal, (Id "x", 1), (Id "a", 1)),
            Comparison (LessThan, (Id "b", 1), (Id "c", 2)) )));
  [%expect {|
    ok
    ok
    ok
    ok
    ok
    |}]

(* Consequence of the same resolution: a parenthesized comparison under
   `|_ _|` is itself read as a cross-world comparison, so it cannot be used as
   an operand of another comparison, even with an explicit index. *)
let%expect_test _ =
  check "|_ (x = a) _|"
    (Relational (Comparison (Equal, (Id "x", 1), (Id "a", 1))));
  check_parse_error "|_ (x = a){1} = b{2} _|";
  [%expect {|
    ok
    parse error
    |}]

(* Symbolic sizes parse to [BVar]. *)
let%expect_test _ =
  let src =
    "// t\nn : Int @size\nx : Int[n]\n%\n%\n\n%\n\n(x ~ U(n))\n|-\n[true]\n"
  in
  let lexbuf = Lexing.from_string src in
  let _, (pf : My_parser.Parsed_file_t.parsed_file_ast) =
    My_parser.File_parser.main My_parser.Lexer.next_token lexbuf
  in
  List.iter pf.ast_variables_types ~f:(fun (x, tau) ->
      Show.line (x ^ " : " ^ Ast.Types.show_annotated_var_type tau));
  Show.line
    (if equal_assertion pf.ast_p (Dist ((Id "x", 1), Uniform (BVar "n"))) then
       "ok"
     else "mismatch");
  [%expect
    {|
    n : { Types.var_type = Int; qualifier = Types.VarSize }
    x : { Types.var_type = Int[n]; qualifier = Types.VarProgram }
    ok
    |}]

(* Line comments drop everything up to the end of the line, whatever the
   characters, but are still only accepted on the first line and right after a
   `%` separator. *)
let%expect_test _ =
  let parses (src : string) : unit =
    match parse_p src with
    | Pure (ValB true) -> Show.line "ok"
    | _ -> Show.line "mismatch"
    | exception My_parser.File_parser.Error -> Show.line "parse error"
  in
  parses "// a-b. 50% |x| : -> ~ [y] {1}\n%\n%\n\n%\n\n[true]\n|-\n[true]\n";
  parses "// t\n%\n// a-b. 50% |x| : -> ~\n%\n\n%\n\n[true]\n|-\n[true]\n";
  parses "// t\nx : Int[4] // trailing\n%\n%\n\n%\n\n[true]\n|-\n[true]\n";
  [%expect {|
    ok
    ok
    parse error
    |}]
