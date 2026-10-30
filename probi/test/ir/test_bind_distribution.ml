open Ir.Types
open Ir.Program_states
open Ir.Expr_gen
open Ir.Distribution
open Test_common.Build
open Base
module Show = Test_common.Show

let print_or_error : distribution Or_error.t -> unit =
  Show.or_error ~ok:show_distribution

(* Bodies used repeatedly below. A body is a pure_expr: an expression that
   cannot mention a distribution. *)

let tau10 = TIntegerBounded (BConst 10)

(* x % 2, of type Int[2] *)
let mod2 (x : string) : pure_expr =
  binop_at Mod (TIntegerBounded (BConst 2)) (bind_var x tau10) (int_lit 2)

(* x * 2, of type Int[20] -- its image is the even numbers below 20, strictly
   smaller than everything of type Int[20]. *)
let times2 (x : string) : pure_expr =
  binop_at Times (TIntegerBounded (BConst 20)) (bind_var x tau10) (int_lit 2)

(* ========================================================================== *)
(* Output type *)

let%expect_test "output type of a Bind is the type of its body" =
  bind_exn "x" (Uniform (BConst 10)) (mod2 "x")
  |> output_type_of_distribution |> Show.basic_var_type;
  [%expect {| Int[2] |}]

(* ========================================================================== *)
(* Printing *)

let%expect_test "a Bind prints as its binder, distribution and body" =
  bind_exn "x" (Uniform (BConst 10)) (mod2 "x") |> Show.distribution;
  [%expect {| (x <- U(10); x % 2) |}]

(* ========================================================================== *)
(* Support: exact image when the body is closed in the binder *)

let%expect_test "support of a Bind is the exact image when the body is closed" =
  (* (x + 3) % 10 is a bijection on 0..9, so the image is everything *)
  let body =
    binop_at Mod tau10
      (binop_at Plus TInteger (bind_var "x" tau10) (int_lit 3))
      (int_lit 10)
  in
  bind_exn "x" (Uniform (BConst 10)) body |> Show.support;
  [%expect
    {| (IntegerV 0), (IntegerV 1), (IntegerV 2), (IntegerV 3), (IntegerV 4), (IntegerV 5), (IntegerV 6), (IntegerV 7), (IntegerV 8), (IntegerV 9) |}]

let%expect_test "the image can be strictly smaller than the body's type" =
  (* x * 2 over 0..9 hits only the even numbers, though its type is Int[20] *)
  let mu = bind_exn "x" (Uniform (BConst 10)) (times2 "x") in
  mu |> output_type_of_distribution |> Show.basic_var_type;
  mu |> Show.support;
  [%expect
    {|
    Int[20]
    (IntegerV 0), (IntegerV 2), (IntegerV 4), (IntegerV 6), (IntegerV 8), (IntegerV 10), (IntegerV 12), (IntegerV 14), (IntegerV 16), (IntegerV 18)
    |}]

let%expect_test "a boolean body whose image is a single value" =
  let body = binop_at LessThan TBoolean (bind_var "x" tau10) (int_lit 100) in
  bind_exn "x" (Uniform (BConst 10)) body |> Show.support;
  [%expect {| (BooleanV true) |}]

let%expect_test "a boolean body whose image is both values" =
  let body = binop_at LessThan TBoolean (bind_var "x" tau10) (int_lit 3) in
  bind_exn "x" (Uniform (BConst 10)) body |> Show.support;
  [%expect {| (BooleanV false), (BooleanV true) |}]

let%expect_test "an open body falls back to the type, widening the support" =
  (* Same body as "strictly smaller" above but with a universal y added, so it
     can no longer be evaluated: the support widens to all of Int[20]. *)
  let body =
    binop_at Times (TIntegerBounded (BConst 20))
      (binop_at Plus TInteger (bind_var "x" tau10)
         (var_e ~qualifier:VarUniversal "y" TInteger))
      (int_lit 2)
  in
  bind_exn "x" (Uniform (BConst 10)) body |> Show.support;
  [%expect
    {| (IntegerV 0), (IntegerV 1), (IntegerV 2), (IntegerV 3), (IntegerV 4), (IntegerV 5), (IntegerV 6), (IntegerV 7), (IntegerV 8), (IntegerV 9), (IntegerV 10), (IntegerV 11), (IntegerV 12), (IntegerV 13), (IntegerV 14), (IntegerV 15), (IntegerV 16), (IntegerV 17), (IntegerV 18), (IntegerV 19) |}]

(* ========================================================================== *)
(* Free variables *)

let%expect_test "fv excludes the binder and keeps the body's other variables" =
  let body =
    binop_at Mod tau10
      (binop_at Plus TInteger (bind_var "x" tau10)
         (var_e ~qualifier:VarUniversal "y" TInteger))
      (int_lit 10)
  in
  bind_exn "x" (dist_var "nu" tau10) body |> fv_distribution |> Show.fv;
  [%expect {| nu, y |}]

let%expect_test
    "the binder is not free even when it shares a name with a variable of the \
     body" =
  bind_exn "x" (Uniform (BConst 10)) (mod2 "x")
  |> fv_distribution |> Set.is_empty |> Show.bool;
  [%expect {| true |}]

(* ========================================================================== *)
(* alpha-equivalence *)

let%expect_test "binds differing only in the binder's name are equal" =
  equal_distribution
    (bind_exn "x" (Uniform (BConst 10)) (mod2 "x"))
    (bind_exn "z" (Uniform (BConst 10)) (mod2 "z"))
  |> Show.bool;
  [%expect {| true |}]

let%expect_test "binds with different bodies are not equal" =
  let mod3 (x : string) =
    binop_at Mod (TIntegerBounded (BConst 3)) (bind_var x tau10) (int_lit 3)
  in
  equal_distribution
    (bind_exn "x" (Uniform (BConst 10)) (mod2 "x"))
    (bind_exn "z" (Uniform (BConst 10)) (mod3 "z"))
  |> Show.bool;
  [%expect {| false |}]

let%expect_test "binds over different distributions are not equal" =
  equal_distribution
    (bind_exn "x" (Uniform (BConst 10)) (mod2 "x"))
    (bind_exn "x" (dist_var "nu" tau10) (mod2 "x"))
  |> Show.bool;
  [%expect {| false |}]

let%expect_test "alpha-equivalence does not capture a free occurrence" =
  (* (a <- U(10); a + a) versus (b <- U(10); b + a), where the second body has
     a free `a`. These are NOT alpha-equivalent -- but renaming the second
     binder onto the first would turn its body into `a + a` and wrongly report
     them equal.

     The free `a` deliberately carries the same annotation a bound occurrence
     would, so that the two bodies are separated by the binding structure alone
     and nothing else: give it a different qualifier and even a naive
     implementation gets this right, for the wrong reason. *)
  let a_plus_a =
    binop_at Plus TInteger (bind_var "a" tau10) (bind_var "a" tau10)
  in
  let b_plus_a =
    binop_at Plus TInteger (bind_var "b" tau10) (bind_var "a" tau10)
  in
  equal_distribution
    (bind_exn "a" (Uniform (BConst 10)) a_plus_a)
    (bind_exn "b" (Uniform (BConst 10)) b_plus_a)
  |> Show.bool;
  [%expect {| false |}]

(* ========================================================================== *)
(* Capture-avoiding substitution *)

let%expect_test "renaming into the binder's name alpha-renames the binder" =
  (* Rename y to x inside (x <- U(10); x + y). The incoming `x` must not be
     captured by the binder, so the binder moves out of the way. *)
  let body =
    binop_at Plus TInteger (bind_var "x" tau10)
      (var_e ~qualifier:VarUniversal "y" TInteger)
  in
  let renamed =
    bind_exn "x" (Uniform (BConst 10)) body
    |> rename_var_distribution "y" (ident ~qualifier:VarUniversal "x" TInteger)
  in
  (* The renamed-in x is free; the binder is not. *)
  fv_distribution renamed |> Show.fv;
  (* And the result is alpha-equal to a bind whose body adds the free x. *)
  let expected =
    bind_exn "w" (Uniform (BConst 10))
      (binop_at Plus TInteger (bind_var "w" tau10)
         (var_e ~qualifier:VarUniversal "x" TInteger))
  in
  equal_distribution renamed expected |> Show.bool;
  [%expect {|
    x
    true |}]

let%expect_test "renaming the binder's own name leaves the body alone" =
  (* `x` inside the body is the binder, not the outer x being renamed. *)
  let renamed =
    bind_exn "x" (Uniform (BConst 10)) (mod2 "x")
    |> rename_var_distribution "x" (ident ~qualifier:VarUniversal "q" TInteger)
  in
  equal_distribution renamed (bind_exn "x" (Uniform (BConst 10)) (mod2 "x"))
  |> Show.bool;
  [%expect {| true |}]

let%expect_test "replacing a value under a binder of the same name is a no-op" =
  let mu = bind_exn "x" (Uniform (BConst 10)) (mod2 "x") in
  let replaced =
    replace_var_distribution
      (ident ~qualifier:VarUniversal "x" TInteger)
      (IntegerV 4) mu
    |> Or_error.ok_exn
  in
  equal_distribution replaced mu |> Show.bool;
  [%expect {| true |}]

let%expect_test "replacing a free variable of the body reaches into it" =
  let body =
    binop_at Plus TInteger (bind_var "x" tau10)
      (var_e ~qualifier:VarUniversal "y" TInteger)
  in
  bind_exn "x" (Uniform (BConst 10)) body
  |> replace_var_distribution
       (ident ~qualifier:VarUniversal "y" TInteger)
       (IntegerV 5)
  |> Or_error.ok_exn |> Show.distribution;
  [%expect {| (x <- U(10); x + 5) |}]

(* ========================================================================== *)
(* mk_bind's checks *)

let%expect_test "mk_bind rejects a body mentioning a program variable" =
  let body = binop_at Plus TInteger (bind_var "x" tau10) (var_e "c" TInteger) in
  mk_bind "x" (Uniform (BConst 10)) body |> print_or_error;
  [%expect
    {| Error: "Body of a Bind mentions program variable c; a distribution cannot depend on the program state" |}]

let%expect_test "mk_bind rejects a binder typed inconsistently with mu" =
  (* The binder is annotated Bool, but U(10) outputs Int[10]. *)
  let body = binop_at And TBoolean (bind_var "x" TBoolean) (bool_e true) in
  mk_bind "x" (Uniform (BConst 10)) body |> print_or_error;
  [%expect
    {| Error: "Binder x of a Bind over U(10) is annotated { Types.var_type = Bool; qualifier = VarBind }, expected a VarBind of a type containing Int[10]" |}]

let%expect_test "mk_bind rejects a binder that is not qualified VarBind" =
  let body =
    binop_at Mod (TIntegerBounded (BConst 2))
      (var_e ~qualifier:VarUniversal "x" tau10) (* universal, not VarBind *)
      (int_lit 2)
  in
  mk_bind "x" (Uniform (BConst 10)) body |> print_or_error;
  [%expect
    {| Error: "Binder x of a Bind over U(10) is annotated { Types.var_type = Int[10]; qualifier = VarUniversal }, expected a VarBind of a type containing Int[10]" |}]

(* The binder's annotation only has to *contain* mu's output type, because all
   mk_bind needs of it is that every value of supp(mu) can be substituted for
   it. Insisting on the exact type would reject the natural annotation for a
   Bind over a delta, whose output type is as narrow as the value it carries. *)

let%expect_test "mk_bind accepts a binder wider than mu's output" =
  let body =
    binop_at Plus (TIntegerBounded (BConst 40))
      (bind_var "x" (TIntegerBounded (BConst 20)))
      (int_lit 20)
  in
  mk_bind "x" (Uniform (BConst 10)) body |> print_or_error;
  [%expect {| (x <- U(10); x + 20) |}]

let%expect_test "mk_bind accepts an unbounded binder" =
  let body = binop_at Plus TInteger (bind_var "x" TInteger) (int_lit 20) in
  mk_bind "x" (Uniform (BConst 10)) body |> print_or_error;
  [%expect {| (x <- U(10); x + 20) |}]

let%expect_test "mk_bind accepts a binder wider than a delta's output" =
  (* get_type (IntegerV 5) is Int[6], so an Int[10] binder is the wide one. *)
  let body = binop_at Plus tau10 (bind_var "x" tau10) (int_lit 1) in
  mk_bind "x" (DeltaV (IntegerV 5)) body |> print_or_error;
  [%expect {| (x <- ẟ((IntegerV 5)); x + 1) |}]

(* A binder narrower than mu's output is the case that matters: substitution
   bounds-checks each value of supp(mu) against the annotation, so a value
   beyond the binder's bound makes subst_bind_body fail. *)
let%expect_test "mk_bind rejects a binder narrower than mu's output" =
  let body =
    binop_at Plus (TIntegerBounded (BConst 20)) (bind_var "x" tau10) (int_lit 0)
  in
  mk_bind "x" (Uniform (BConst 20)) body |> print_or_error;
  [%expect
    {| Error: "Binder x of a Bind over U(20) is annotated { Types.var_type = Int[10]; qualifier = VarBind }, expected a VarBind of a type containing Int[20]" |}]

(* Checked over every occurrence, not over the deduplicated free-variable list. *)
let%expect_test "mk_bind rejects on any occurrence not containing annotation" =
  let body =
    binop_at Plus (TIntegerBounded (BConst 30)) (bind_var "x" tau10)
      (bind_var "x" (TIntegerBounded (BConst 20)))
  in
  mk_bind "x" (Uniform (BConst 20)) body |> print_or_error;
  [%expect
    {| Error: "Binder x of a Bind over U(20) is annotated { Types.var_type = Int[10]; qualifier = VarBind }, expected a VarBind of a type containing Int[20]" |}]

(* Same body, but now every occurrence is wide enough. Substitution has to
   reach both of them: replace_var_pure_expr matches occurrences up to the
   width of an integer type, so the Int[20] and the Int[30] occurrence are both
   replaced and nothing survives as a free variable. *)
let%expect_test "substitution reaches occurrences with drifted annotations" =
  let body =
    binop_at Plus (TIntegerBounded (BConst 50))
      (bind_var "x" (TIntegerBounded (BConst 20)))
      (bind_var "x" (TIntegerBounded (BConst 30)))
  in
  mk_bind "x" (Uniform (BConst 20)) body |> Or_error.ok_exn |> Show.distribution;
  subst_bind_body "x" body (IntegerV 3)
  |> Show.or_error ~ok:(fun e -> show_expr pp_nothing e.expr);
  (* And no occurrence is left behind: the body evaluates to a value. *)
  eval_bind_body "x" body (IntegerV 3)
  |> Show.option ~none:"not a value" show_value;
  [%expect {|
    (x <- U(20); x + x)
    6
    (IntegerV 6)
    |}]

let%expect_test "mk_bind alpha-renames a binder that would shadow mu" =
  (* The binder is called nu, which is also the distribution mu depends on.
     mk_bind moves the binder out of the way so `nu` in mu stays visible. *)
  let body =
    binop_at Mod (TIntegerBounded (BConst 2)) (bind_var "nu" tau10) (int_lit 2)
  in
  let mu = mk_bind "nu" (dist_var "nu" tau10) body |> Or_error.ok_exn in
  (* nu is still free -- it is the distribution, not the binder. *)
  fv_distribution mu |> Show.fv;
  (* And the result is alpha-equal to the same bind with an unrelated binder. *)
  let expected =
    bind_exn "w" (dist_var "nu" tau10)
      (binop_at Mod (TIntegerBounded (BConst 2)) (bind_var "w" tau10)
         (int_lit 2))
  in
  equal_distribution mu expected |> Show.bool;
  [%expect {|
    nu
    true |}]

(* ========================================================================== *)
(* eval_bind_body *)

let%expect_test
    "eval_bind_body evaluates a closed body, and gives up on an open one" =
  eval_bind_body "x" (times2 "x") (IntegerV 7) |> Show.option show_value;
  let open_body =
    binop_at Times (TIntegerBounded (BConst 20))
      (binop_at Plus TInteger (bind_var "x" tau10)
         (var_e ~qualifier:VarUniversal "y" TInteger))
      (int_lit 2)
  in
  eval_bind_body "x" open_body (IntegerV 7) |> Show.option show_value;
  [%expect {|
    (IntegerV 14)
    None
    |}]
