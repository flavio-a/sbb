(** Characterization tests for [Smtencoding.Invert_functions.is_invertible],
    pinned against the current Z3-based implementation before the smtml
    migration. Cases are drawn from real invertibility checks that arise while
    proving the goals in [test-inputs/].

    The values are built directly, without the parser, so that they mirror the
    shapes [is_invertible] sees when [Solver.Distr_matching] calls it on a real
    proof goal. *)

open Ir.Types
open Ir.Expr
open! Base
open Test_common.Build
open Smt_fixtures
module Show = Test_common.Show

let print_invertible ?timeout_ms (e : typed_expr)
    (y_vec : annotated_identifier list) (x : annotated_identifier) =
  let saved = Local_config.get () in
  Option.iter timeout_ms ~f:(fun invert_functions_timeout ->
      Local_config.init { saved with invert_functions_timeout });
  let result = Smtencoding.Invert_functions.is_invertible ctx e y_vec x in
  Local_config.init saved;
  Show.bool result

let print_injective (e : typed_expr) (y_vec : annotated_identifier list)
    (x : annotated_identifier) =
  Smtencoding.Invert_functions.is_injective ctx e y_vec x |> Show.bool

(* otp-unary: |(c = k ^ m){1}|, matching k ~ flip against the goal's c ~ flip,
   with m ~ Ber(p) as the fixed parameter. XOR is self-inverse, so this
   should be invertible (Boolean targets get a full, non-affine-restricted
   SMT search). *)
let%expect_test "otp-unary: k ^ m, solving for k" =
  let k = ident "k" TBoolean in
  let m = ident "m" TBoolean in
  print_invertible (binop Xor (id_e k) (id_e m)) [ m ] k;
  [%expect {| true |}]

(* otp-unary-scale-up: |(c = (k + m) % 32){1}|, matching k ~ U(32) against
   c ~ U(32), with m as the fixed parameter. Addition mod n is self-inverse,
   so this is mathematically invertible.

   Despite being mathematically true, this caused a regression in smtml (see
   related branch). *)
let%expect_test "otp-unary-scale-up: (k + m) % 32, solving for k" =
  let k = ident "k" (TIntegerBounded (BConst 32)) in
  let m = ident "m" TInteger in
  print_invertible (binop Mod (binop Plus (id_e k) (id_e m)) (int_e 32)) [ m ] k;
  [%expect {| true |}]

(* multiparty-sum-bluebell-inside: |(r23 = (x2 - r21 - r22) % 101){1}|. In the
   actual proof this is solved for r21 (~ unifp), with r22 fixed as a
   parameter, to transfer r21's uniformity onto r23. Self-inverse
   (subtraction mod n), so should be invertible. *)
let%expect_test
    "multiparty-sum-bluebell-inside: (x2 - r21 - r22) % 101, solving for r21" =
  let x2 = ident "x2" TInteger in
  let r21 = ident "r21" (TIntegerBounded (BConst 101)) in
  let r22 = ident "r22" (TIntegerBounded (BConst 101)) in
  let e =
    binop Mod
      (binop Minus (binop Minus (id_e x2) (id_e r21)) (id_e r22))
      (int_e 101)
  in
  print_invertible e [ x2; r22 ] r21;
  [%expect {| true |}]

(* The polynomial hash shared by the next two cases:
   (a0 + a1*x + a2*x*x) % 19. *)
let poly_hash a0 a1 a2 x =
  binop Mod
    (binop Plus
       (binop Plus (id_e a0) (binop Times (id_e a1) (id_e x)))
       (binop Times (id_e a2) (binop Times (id_e x) (id_e x))))
    (int_e 19)

(* poly-hash-unif: |(hx = (a0 + (a1*x) + (a2*x*x)) % 19){1}|. Solved for a0
   (~ unifp), with a1, a2, x fixed, to show hx ~ unifp. NOT invertible under
   this search, even though inverting for a0 alone is trivial (v - a1*x -
   a2*x*x): for Integer-typed targets the candidate f_inv is restricted to an
   affine combination with *fixed* (or boolean-conditioned) coefficients per
   parameter (see [define_f_linear]), and a1, a2, x are all Int-typed, so no
   coefficient may vary with another parameter's value. The needed correction
   term is a product of two Int params (a1*x, a2*x*x), which no fixed-
   coefficient affine formula can reproduce for every a1/a2/x. Confirmed
   genuinely UNSAT (not a timeout) by re-running the check with a 120s
   timeout, well above the 1s default. *)
let%expect_test "poly-hash-unif: (a0 + a1*x + a2*x*x) % 19, solving for a0" =
  let a0 = ident "a0" (TIntegerBounded (BConst 19)) in
  let a1 = ident "a1" (TIntegerBounded (BConst 19)) in
  let a2 = ident "a2" (TIntegerBounded (BConst 19)) in
  let x = ident ~qualifier:VarUniversal "x" (TIntegerBounded (BConst 16)) in
  print_invertible (poly_hash a0 a1 a2 x) [ a1; a2; x ] a0;
  [%expect {| false |}]

(* poly-hash-indep: same equation as above, but solving for x itself (~
   unifu) instead of a0. Not actually exercised by the solver today (this
   input is still open, see TODO.md) but a useful negative case: the a2*x*x
   term is quadratic in x, outside the affine-candidate search used for
   Integer-typed targets, and genuinely not a bijection in general. *)
let%expect_test "poly-hash-indep: (a0 + a1*x + a2*x*x) % 19, solving for x" =
  let a0 = ident "a0" (TIntegerBounded (BConst 19)) in
  let a1 = ident "a1" (TIntegerBounded (BConst 19)) in
  let a2 = ident "a2" (TIntegerBounded (BConst 19)) in
  let x = ident ~qualifier:VarUniversal "x" (TIntegerBounded (BConst 16)) in
  print_invertible (poly_hash a0 a1 a2 x) [ a0; a1; a2 ] x;
  [%expect {| false |}]

(* ot-unif: |(f1c = ((c ? m1 : m0) + r1d) % 4){1}|, solving for r1d (~
   unifn), with c, m0, m1 fixed, to transfer r1d's uniformity onto f1c.
   Affine in r1d; the (c ? m1 : m0) term is exactly what the
   boolean-conditioned coefficients in the affine search are meant to
   absorb (coefficients on m0/m1 can depend on the boolean parameter c: pick
   b=0, a_r1d=1, a_m1=-1, a_m0=0 when c, and a_m0=-1, a_m1=0 when not c), so
   this is genuinely invertible. With the CLI's default 1s
   [invert_functions_timeout] Z3 currently returns UNKNOWN on this quantified
   formula (mapped to [false]) rather than finding that model in time; at 30s
   it reliably returns SAT. We use a longer timeout here to pin the correct,
   stable verdict rather than a timing artifact that would make this test
   flaky across machines/backends. This does mean the *default* 1s budget can
   currently produce a false negative for this exact shape during real proof
   search. *)
let%expect_test "ot-unif: ((c ? m1 : m0) + r1d) % 4, solving for r1d" =
  let c = ident "c" TBoolean in
  let m0 = ident "m0" TInteger in
  let m1 = ident "m1" TInteger in
  let r1d = ident "r1d" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus (ternary TInteger (id_e c) (id_e m1) (id_e m0)) (id_e r1d))
      (int_e 4)
  in
  print_invertible ~timeout_ms:30000 e [ c; m0; m1 ] r1d;
  [%expect {| true |}]

(* ========================================================================== *)
(* Bounded integer parameters *)

(* These are the queries test-inputs/ot-unif sends during UNIF-TRANS, but with
   every integer parameter declared [Int[N]] instead of [Int]. With unbounded
   parameters Z3's answer on the quantified mod-arithmetic query is unstable
   (the ot-unif test above needs a 30s timeout); bounding the parameters is
   what makes it stable. All use the default timeout. *)

(* ot-unif, N = 4: |(f1c = ((c ? m1 : m0) + r1d) % 4){1}|, solving for r1d with
   c, m0, m1 fixed. Mathematically invertible. *)
let%expect_test "inv_b % 4: ((c ? m1 : m0) + r1d) % 4, solving for r1d" =
  let c = ident "c" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 4)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 4)) in
  let r1d = ident "r1d" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 4)) (id_e c) (id_e m1) (id_e m0))
         (id_e r1d))
      (int_e 4)
  in
  print_invertible e [ c; m0; m1 ] r1d;
  [%expect {| true |}]

(* Variant of the above where the inverted variable x sits in the first branch
   of a second ternary: ((c ? m1 : m0) + (vq ? x : r1)) % 4. Not invertible:
   when vq is false, x disappears from the expression. *)
let%expect_test "noinv_x_first_b % 4: (.. + (vq ? x : r1)) % 4, solving for x" =
  let c = ident "c" TBoolean in
  let vq = ident "vq" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 4)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 4)) in
  let r1 = ident "r1" (TIntegerBounded (BConst 4)) in
  let x = ident "x" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 4)) (id_e c) (id_e m1) (id_e m0))
         (ternary (TIntegerBounded (BConst 4)) (id_e vq) (id_e x) (id_e r1)))
      (int_e 4)
  in
  print_invertible e [ c; m0; m1; vq; r1 ] x;
  [%expect {| false |}]

(* As above, with x in the second branch: ((c ? m1 : m0) + (vq ? r0 : x)) % 4.
   Not invertible: when vq is true, x disappears. *)
let%expect_test "noinv_x_second_b % 4: (.. + (vq ? r0 : x)) % 4, solving for x"
    =
  let c = ident "c" TBoolean in
  let vq = ident "vq" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 4)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 4)) in
  let r0 = ident "r0" (TIntegerBounded (BConst 4)) in
  let x = ident "x" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 4)) (id_e c) (id_e m1) (id_e m0))
         (ternary (TIntegerBounded (BConst 4)) (id_e vq) (id_e r0) (id_e x)))
      (int_e 4)
  in
  print_invertible e [ c; m0; m1; vq; r0 ] x;
  [%expect {| false |}]

(* Same as the first case, with N = 16. Mathematically invertible. *)
let%expect_test "inv_b % 16: ((c ? m1 : m0) + r1d) % 16, solving for r1d" =
  let c = ident "c" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 16)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 16)) in
  let r1d = ident "r1d" (TIntegerBounded (BConst 16)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 16)) (id_e c) (id_e m1) (id_e m0))
         (id_e r1d))
      (int_e 16)
  in
  print_invertible e [ c; m0; m1 ] r1d;
  [%expect {| true |}]

(* Same as the second case, with N = 16. Not invertible. *)
let%expect_test "noinv_x_first_b % 16: (.. + (vq ? x : r1)) % 16, solving for x"
    =
  let c = ident "c" TBoolean in
  let vq = ident "vq" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 16)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 16)) in
  let r1 = ident "r1" (TIntegerBounded (BConst 16)) in
  let x = ident "x" (TIntegerBounded (BConst 16)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 16)) (id_e c) (id_e m1) (id_e m0))
         (ternary (TIntegerBounded (BConst 16)) (id_e vq) (id_e x) (id_e r1)))
      (int_e 16)
  in
  print_invertible e [ c; m0; m1; vq; r1 ] x;
  [%expect {| false |}]

(* ========================================================================== *)
(* Candidate search and check *)

(* is_invertible only runs search_inverse. These test the search together with
   check_candidate, which verifies a candidate inverse without quantifiers.
   Here every modulus is concrete. *)

let show_status (status : Z3.Solver.status) : unit =
  Z3.Solver.string_of_status status |> Show.line

let int_numeral (n : int) : Z3.Expr.expr =
  Z3.Arithmetic.Integer.mk_numeral_i ctx n

(* The candidate found for inv_b % 4 passes the check at the same modulus:
   check_candidate agrees with the search it complements. *)
let%expect_test "the candidate found for inv_b % 4 checks at modulus 4" =
  let c = ident "c" TBoolean in
  let m0 = ident "m0" (TIntegerBounded (BConst 4)) in
  let m1 = ident "m1" (TIntegerBounded (BConst 4)) in
  let r1d = ident "r1d" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 4)) (id_e c) (id_e m1) (id_e m0))
         (id_e r1d))
      (int_e 4)
  in
  let params = [ c; m0; m1 ] in
  let instance =
    Smtencoding.Invert_functions.instance_of_expr ctx e params r1d
  in
  let status, candidate =
    Smtencoding.Invert_functions.search_inverse ctx ~params ~x:r1d [ instance ]
  in
  show_status status;
  Smtencoding.Invert_functions.check_candidate ctx ~f:instance.f
    ~dom:instance.dom ~x:r1d ~params
    ~modulus:(Some (int_numeral 4))
    ~assumptions:[]
    (Option.value_exn candidate)
  |> show_status;
  [%expect {|
    satisfiable
    unsatisfiable
    |}]

(* otp: (x + vq) % 4. The inverse is (v - vq) % 4; the check rejects (v + vq)
   % 4, which only agrees with it when vq is 0 or 2. *)
let%expect_test "check_candidate on the right and a wrong inverse of otp % 4" =
  let x = ident "x" (TIntegerBounded (BConst 4)) in
  let vq = ident "vq" (TIntegerBounded (BConst 4)) in
  let e = binop Mod (binop Plus (id_e x) (id_e vq)) (int_e 4) in
  let instance = Smtencoding.Invert_functions.instance_of_expr ctx e [ vq ] x in
  let check (a_vq : int) =
    Smtencoding.Invert_functions.check_candidate ctx ~f:instance.f
      ~dom:instance.dom ~x ~params:[ vq ]
      ~modulus:(Some (int_numeral 4))
      ~assumptions:[]
      { b = int_numeral 0; a = [ int_numeral 1; int_numeral a_vq ] }
    |> show_status
  in
  check (-1);
  check 1;
  [%expect {|
    unsatisfiable
    satisfiable
    |}]

(* ========================================================================== *)
(* Checking against a symbolic modulus *)

(* Searching for inverse at a symbolic modulus always fail, therefore we search
   for a candidate at several concrete moduli, then check it with the modulus a
   symbolic Z3 constant [n] (with [n >= 1]). The params are bounded by [n] in
   [dom]: without those bounds Z3 answers [unknown] on the check. *)

(* The symbolic pieces, built by hand. The constants are named like the IR
   identifiers, so they are the same Z3 constants. *)
let sym_n : Z3.Expr.expr = Z3.Arithmetic.Integer.mk_const_s ctx "n"

let sym_assumptions : Z3.Expr.expr list =
  [ Z3.Arithmetic.mk_ge ctx sym_n (int_numeral 1) ]

(* [0 <= y /\ y < n] for an integer constant [y]. *)
let bounded_by_n (y : Z3.Expr.expr) : Z3.Expr.expr =
  Z3.Boolean.mk_and ctx
    [
      Z3.Arithmetic.mk_le ctx (int_numeral 0) y; Z3.Arithmetic.mk_lt ctx y sym_n;
    ]

let sym_int (name : string) : Z3.Expr.expr =
  Z3.Arithmetic.Integer.mk_const_s ctx name

(* otp: (x + vq) % M. [params] and [x] are only used for their names and sorts,
   so the idents of any one of the M variants work for all of them. *)
let otp_instances_and_idents () =
  let build m =
    let x = ident "x" (TIntegerBounded (BConst m)) in
    let vq = ident "vq" (TIntegerBounded (BConst m)) in
    let e = binop Mod (binop Plus (id_e x) (id_e vq)) (int_e m) in
    (Smtencoding.Invert_functions.instance_of_expr ctx e [ vq ] x, x, vq)
  in
  let instances = List.map [ 5; 7; 8 ] ~f:build in
  let _, x, vq = List.hd_exn instances in
  (List.map instances ~f:(fun (i, _, _) -> i), x, vq)

let otp_symbolic_f () =
  Z3.Arithmetic.Integer.mk_mod ctx
    (Z3.Arithmetic.mk_add ctx [ sym_int "x"; sym_int "vq" ])
    sym_n

let otp_symbolic_dom () =
  Z3.Boolean.mk_and ctx
    [ bounded_by_n (sym_int "x"); bounded_by_n (sym_int "vq") ]

let%expect_test
    "otp: a candidate found at {5,7,8} checks against a symbolic modulus" =
  let instances, x, vq = otp_instances_and_idents () in
  let status, candidate =
    Smtencoding.Invert_functions.search_inverse ctx ~params:[ vq ] ~x instances
  in
  show_status status;
  (match candidate with
  | None -> Show.line "no candidate"
  | Some candidate ->
      Smtencoding.Invert_functions.check_candidate ctx ~f:(otp_symbolic_f ())
        ~dom:(otp_symbolic_dom ()) ~x ~params:[ vq ] ~modulus:(Some sym_n)
        ~assumptions:sym_assumptions candidate
      |> show_status);
  [%expect {|
    satisfiable
    unsatisfiable
    |}]

let%expect_test "otp: a wrong candidate fails against a symbolic modulus" =
  let _, x, vq = otp_instances_and_idents () in
  Smtencoding.Invert_functions.check_candidate ctx ~f:(otp_symbolic_f ())
    ~dom:(otp_symbolic_dom ()) ~x ~params:[ vq ] ~modulus:(Some sym_n)
    ~assumptions:sym_assumptions
    { b = int_numeral 0; a = [ int_numeral 1; int_numeral 1 ] }
  |> show_status;
  [%expect {| satisfiable |}]

(* inv_b: ((c ? m1 : m0) + r1d) % M, solving for r1d. *)
let inv_b_search () =
  let build m =
    let c = ident "c" TBoolean in
    let m0 = ident "m0" (TIntegerBounded (BConst m)) in
    let m1 = ident "m1" (TIntegerBounded (BConst m)) in
    let r1d = ident "r1d" (TIntegerBounded (BConst m)) in
    let e =
      binop Mod
        (binop Plus
           (ternary (TIntegerBounded (BConst m)) (id_e c) (id_e m1) (id_e m0))
           (id_e r1d))
        (int_e m)
    in
    ( Smtencoding.Invert_functions.instance_of_expr ctx e [ c; m0; m1 ] r1d,
      [ c; m0; m1 ],
      r1d )
  in
  let built = List.map [ 5; 7; 8 ] ~f:build in
  let _, params, r1d = List.hd_exn built in
  let status, candidate =
    Smtencoding.Invert_functions.search_inverse ctx ~params ~x:r1d
      (List.map built ~f:(fun (i, _, _) -> i))
  in
  (status, candidate, params, r1d)

let inv_b_symbolic_f () =
  Z3.Arithmetic.Integer.mk_mod ctx
    (Z3.Arithmetic.mk_add ctx
       [
         Z3.Boolean.mk_ite ctx
           (Z3.Expr.mk_const_s ctx "c" (Z3.Boolean.mk_sort ctx))
           (sym_int "m1") (sym_int "m0");
         sym_int "r1d";
       ])
    sym_n

let%expect_test
    "inv_b: a candidate found at {5,7,8} checks against a symbolic modulus" =
  let status, candidate, params, r1d = inv_b_search () in
  show_status status;
  (match candidate with
  | None -> Show.line "no candidate"
  | Some candidate ->
      Smtencoding.Invert_functions.check_candidate ctx ~f:(inv_b_symbolic_f ())
        ~dom:
          (Z3.Boolean.mk_and ctx
             (List.map [ "r1d"; "m0"; "m1" ] ~f:(fun n ->
                  bounded_by_n (sym_int n))))
        ~x:r1d ~params ~modulus:(Some sym_n) ~assumptions:sym_assumptions
        candidate
      |> show_status);
  [%expect {|
    satisfiable
    unsatisfiable
    |}]

(* Same check without the bounds on m0, m1. The candidate is still a right
   inverse for any value of (c ? m1 : m0), but Z3 cannot prove it: the
   findings saw UNKNOWN at the full timeout, so a short one keeps this cheap. *)
let%expect_test "inv_b: dropping the bounds on m0, m1 loses the check" =
  let status, candidate, params, r1d = inv_b_search () in
  show_status status;
  (match candidate with
  | None -> Show.line "no candidate"
  | Some candidate ->
      let saved = Local_config.get () in
      Local_config.init { saved with invert_functions_timeout = 500 };
      let result =
        Smtencoding.Invert_functions.check_candidate ctx
          ~f:(inv_b_symbolic_f ())
          ~dom:(bounded_by_n (sym_int "r1d"))
          ~x:r1d ~params ~modulus:(Some sym_n) ~assumptions:sym_assumptions
          candidate
      in
      Local_config.init saved;
      Show.line
        (match result with
        | Z3.Solver.UNSATISFIABLE -> "verified"
        | Z3.Solver.SATISFIABLE | Z3.Solver.UNKNOWN -> "not verified"));
  [%expect {|
    satisfiable
    not verified
    |}]

(* ========================================================================== *)
(* is_injective *)

(* von-neumann-extractor-obiwan: P owns `C mu -> l . |len = l|` and Q wants
   `C ?mu1 -> l1 . |len + 1 = l1|`, so the conditioning is pushed forward
   along (+1). That is only sound when the function is injective, which this
   is. *)
let%expect_test "obiwan: x + 1 is injective in x" =
  let x = ident ~qualifier:VarBind "x" TInteger in
  print_injective (binop Plus (id_e x) (int_e 1)) [] x;
  [%expect {| true |}]

(* The push-forward that multiparty-sum needs, (x1, x2, x3) |-> (x1, x2 + x3),
   is not injective -- and that is fine there, because it matches a plain
   `e ~ mu` leaf rather than a conditioning. Here we only check that asking
   about a pair-typed binder answers false instead of raising: the Z3 encoding
   has no sort for a pair (mk_constraint_of_type and declare_f_inv both
   failwith on one), and a push-forward binder is pair-typed whenever the
   distribution it ranges over is. *)
let%expect_test "a pair-typed binder answers false rather than raising" =
  let v = ident ~qualifier:VarBind "v" (TPair (TInteger, TInteger)) in
  print_injective (fst_e (id_e v)) [] v;
  [%expect {| false |}]

(* ========================================================================== *)
(* Pair-typed parameters *)

(* A pair-typed parameter is split into its scalar leaves, each quantified over
   its own domain, so the answer is the one for its components. *)
let%expect_test "a pair-typed parameter is split into its components" =
  let x = ident ~qualifier:VarBind "x" TInteger in
  let y = ident "y" (TPair (TInteger, TInteger)) in
  print_injective (binop Plus (id_e x) (fst_e (id_e y))) [ y ] x;
  [%expect {| true |}]

(* multiparty-sum-bluebell-inside, after conditioning on (x2, x3) as the pair vq
   and on r22 as v2: |r23 = (fst(vq) - r21 - v2) % 101|, solved for r21 ~ U(101)
   by UNIF-TRANS. *)
let%expect_test
    "multiparty-sum-bluebell-inside: (fst(vq) - r21 - v2) % 101, solving for \
     r21" =
  let vq =
    ident ~qualifier:VarConditioning "vq"
      (TPair (TIntegerBounded (BConst 101), TIntegerBounded (BConst 101)))
  in
  let v2 =
    ident ~qualifier:VarConditioning "v2" (TIntegerBounded (BConst 101))
  in
  let r21 = ident "r21" (TIntegerBounded (BConst 101)) in
  let e =
    binop Mod
      (binop Minus (binop Minus (fst_e (id_e vq)) (id_e r21)) (id_e v2))
      (int_e 101)
  in
  print_invertible e [ vq; v2 ] r21;
  [%expect {| true |}]

(* Not invertible at fst(y) = 0: the leaves of y really are universally
   quantified over their domains, not fixed to a value that would help. *)
let%expect_test "a pair-typed parameter can make the function non-invertible" =
  let y =
    ident "y" (TPair (TIntegerBounded (BConst 4), TIntegerBounded (BConst 4)))
  in
  let x = ident "x" (TIntegerBounded (BConst 4)) in
  let e =
    binop Mod
      (binop Plus (binop Times (fst_e (id_e y)) (id_e x)) (snd_e (id_e y)))
      (int_e 4)
  in
  print_invertible e [ y ] x;
  [%expect {| false |}]

(* A nested pair with a boolean leaf: the boolean must end up among the
   parameters the affine coefficients are chosen by, as for
   (c ? m1 : m0) + x. *)
let%expect_test "a nested pair-typed parameter with a boolean leaf" =
  let y =
    ident "y"
      (TPair
         ( TPair (TBoolean, TIntegerBounded (BConst 2)),
           TIntegerBounded (BConst 2) ))
  in
  let x = ident "x" (TIntegerBounded (BConst 2)) in
  let inner = fst_e (id_e y) in
  let e =
    binop Mod
      (binop Plus
         (ternary (TIntegerBounded (BConst 2)) (fst_e inner) (snd_e inner)
            (snd_e (id_e y)))
         (id_e x))
      (int_e 2)
  in
  print_invertible e [ y ] x;
  [%expect {| true |}]

(* ========================================================================== *)
(* The cache policy *)

(* is_invertible answers false to both UNSATISFIABLE and UNKNOWN, but they are
   not the same thing, and the cache is where the difference bites: freezing an
   UNKNOWN as a verdict loses any proof that needed a bigger budget. That is
   not hypothetical -- test-inputs/ot-unif went from Solved to SMTFailure while
   this cache was being written.

   Tested through reusable_answer rather than through the solver, so it does
   not depend on how long Z3 happens to take on a given machine. *)

let print_reuse (cached : Z3.Solver.status * int) (timeout : int) : unit =
  (match Smtencoding.Invert_functions.reusable_answer timeout cached with
    | None -> "ask again"
    | Some Z3.Solver.SATISFIABLE -> "reuse satisfiable"
    | Some Z3.Solver.UNSATISFIABLE -> "reuse unsatisfiable"
    | Some Z3.Solver.UNKNOWN -> "reuse unknown")
  |> Show.line

let%expect_test "a verdict is reused at any budget, even a smaller one" =
  print_reuse (Z3.Solver.SATISFIABLE, 30000) 1;
  print_reuse (Z3.Solver.UNSATISFIABLE, 30000) 1;
  [%expect {|
    reuse satisfiable
    reuse unsatisfiable
    |}]

let%expect_test "an unknown is re-asked only with more time" =
  print_reuse (Z3.Solver.UNKNOWN, 1000) 30000;
  print_reuse (Z3.Solver.UNKNOWN, 1000) 1000;
  print_reuse (Z3.Solver.UNKNOWN, 1000) 500;
  [%expect {|
    ask again
    reuse unknown
    reuse unknown
    |}]
