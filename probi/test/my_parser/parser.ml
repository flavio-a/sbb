(** Tests for the merged [expr] grammar: arithmetic and boolean sub-expressions
    (comparisons, /\, \/, ternary, arithmetic) now nest arbitrarily, matching
    what [Ir.Expr.expr] already supported. Each test parses a minimal full input
    file and inspects the raw AST for [p] (before typechecking), so these are
    purely about parsing/precedence, not about whether the resulting assertion
    typechecks. *)

open Ast.Syntax
open Base

(* Wraps a single assertion body in a minimal, otherwise-empty input file. *)
let wrap (p : string) : string =
  Printf.sprintf
    "// test\n\
     x : Int[4]\n\
     a : Int[4]\n\
     b : Int[4]\n\
     c : Int[4]\n\
     d : Int[4]\n\
     e : Int[4]\n\
     m : Int[4]\n\
     r0 : Int[4]\n\
     r1 : Int[4]\n\
     %%\n\
     %%\n\n\
     %%\n\n\
     %s\n\
     |-\n\
     [true]\n"
    p

let parse_p (src : string) : assertion =
  let lexbuf = Lexing.from_string src in
  let _, (pf : My_parser.Parsed_file_t.parsed_file_ast) =
    My_parser.File_parser.main My_parser.Lexer.next_token lexbuf
  in
  pf.ast_p

let check (p_src : string) (expected : assertion) : unit =
  let got = parse_p (wrap p_src) in
  if equal_assertion got expected then Stdlib.print_endline "ok"
  else Stdlib.print_endline "mismatch"

let check_parse_error (p_src : string) : unit =
  match parse_p (wrap p_src) with
  | _ -> Stdlib.print_endline "unexpected success"
  | exception My_parser.File_parser.Error -> Stdlib.print_endline "parse error"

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
    (Pure (MarginalEq (Uniform 4, [ 0 ], Uniform 4)));
  [%expect {| ok |}]

(* A malformed expression is still rejected. *)
let%expect_test _ =
  check_parse_error "[(x = ]";
  [%expect {| parse error |}]
