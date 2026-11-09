open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Solver.Distr_matching
open Base
open Test_common.Build
open Solver_fixtures
module Show = Test_common.Show

let x1 = var_e "x1" TBoolean
let x2 = var_e "x2" (TIntegerBounded (BConst 10))
let pair12 = pair x1 x2
let flip = BernoulliF 0.5
let unif10 = Uniform (BConst 10)

let mk_dist_evar (id : string) (tau : basic_var_type) : distribution =
  dist_var ~qualifier:VarExistential id tau

(* [|v = e|], the body making [e] partition a conditioning on [v] *)
let alias (v : string) (e : typed_expr) : assertion =
  Sure (binop_at Equal TBoolean (var_e ~qualifier:VarConditioning v e.tau) e)
  |> aoat

let string_of_distr_match (dm : distr_match) : string =
  match dm with
  | DMDist (e, mu) ->
      Printf.sprintf "DMDist (%s, %s)"
        (Ir.Printer.string_of_expr e)
        (show_distribution mu)
  | DMConditioning (_, r) ->
      Printf.sprintf "DMConditioning (_, %s)" (Ir.Printer.string_of_expr r)

(* A push-forward's binder is the constant "#x_pf" (renamed only to avoid
   capture), so these expectations can print it verbatim. *)
let print_result (result : distr_match_result option) : unit =
  Show.option
    (fun ({ matched; frame; unifiers } : distr_match_result) ->
      Printf.sprintf "matched: %s\nframe: %s\nunifiers: [%s]"
        (string_of_distr_match matched)
        (Ir.Printer.string_of_assertion (Star frame |> aoat))
        (List.map unifiers ~f:string_of_unifier |> String.concat ~sep:"; "))
    result

(** [find_matching_distr] with the flags every test below wants on, so that the
    two that vary one of them say so at the call site. *)
let find_matching ?(push_forward = true) ?(allow_own_var_change = true)
    ?(lambda = []) p0 e mu =
  find_matching_distr ~push_forward ~allow_own_var_change ctx lambda [] p0 e mu

(* ========================================================================== *)
(* find_matching_distr: splitting a pair target is not this function's job *)

let%expect_test
    "a ground IndepProd against separate P facts is not matched here" =
  let p0 = Star [ aoat (Dist (x1, flip)); aoat (Dist (x2, unif10)) ] |> aoat in
  find_matching p0 pair12 (IndepProd (flip, unif10)) |> print_result;
  [%expect {| None |}]

let%expect_test "an unresolved evar at a pair type is not matched here" =
  let p0 = Star [ aoat (Dist (x1, flip)); aoat (Dist (x2, unif10)) ] |> aoat in
  find_matching p0 pair12
    (mk_dist_evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))))
  |> print_result;
  [%expect {| None |}]

let%expect_test
    "an unresolved evar at a pair type is matched here if the pair is explicit \
     in P" =
  let p0 = aoat (Dist (pair12, IndepProd (flip, unif10))) in
  find_matching p0 pair12
    (mk_dist_evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))))
  |> print_result;
  [%expect
    {|
    matched: DMDist ((x1 , x2), Ber(0.50) ⊗ U(10))
    frame:
    unifiers: [?mu := Ber(0.50) ⊗ U(10)]
    |}]

(* The projections of such a goal, on the other hand, are matched here as
   ordinary targets -- including through UNIF-TRANS, which is what makes the
   split worth offering. P owns d, and the goal's [snd] is ¬d, an invertible
   function of it. This is the shape test-inputs/temp/ot-indep-fixed-half-1-1
   produces after a conditioning is instantiated. *)
let%expect_test "a projection of a pair goal is matched through UNIF-TRANS" =
  let d = var_e "d" TBoolean in
  let p0 = Star [ aoat (Dist (x2, unif10)); aoat (Dist (d, flip)) ] |> aoat in
  find_matching p0 (unop Not d) flip |> print_result;
  [%expect
    {|
    matched: DMDist (¬(d), Ber(0.50))
    frame: x2 ~ U(10)
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: constant expressions *)

let a_univ = var_e ~qualifier:VarUniversal "a" TInteger
let b_univ = var_e ~qualifier:VarUniversal "b" TInteger

let lambda_ab =
  [
    Solver.State_t.QIUniversal ("a", TBasic TInteger);
    Solver.State_t.QIUniversal ("b", TBasic TInteger);
  ]

let%expect_test "an operation on quantified variables is the Dirac on it" =
  let p0 = aoat (Dist (x1, flip)) in
  find_matching ~lambda:lambda_ab p0
    (binop Plus a_univ (binop Times b_univ (int_lit 2)))
    (mk_dist_evar "nu" TInteger)
  |> print_result;
  [%expect
    {|
    matched: DMDist ((a + (b * 2)), (#x_c@0 <- U(1); a + b * 2))
    frame: x1 ~ Ber(0.50)
    unifiers: [nu := (#x_c@0 <- U(1); a + b * 2)]
    |}]

let%expect_test "a constant operation reducing to a variable is its DeltaI" =
  let p0 = aoat (Dist (x1, flip)) in
  find_matching ~lambda:lambda_ab p0
    (snd_e (pair (binop Plus a_univ (int_lit 1)) b_univ))
    (mk_dist_evar "nu" TInteger)
  |> print_result;
  [%expect
    {|
    matched: DMDist (snd(((a + 1) , b)), ẟ(b))
    frame: x1 ~ Ber(0.50)
    unifiers: [nu := ẟ(b)]
    |}]

let%expect_test "an operation mentioning a program variable is not constant" =
  let p0 = aoat (Dist (x2, unif10)) in
  find_matching ~push_forward:false ~lambda:lambda_ab p0 (binop Plus a_univ x2)
    (mk_dist_evar "nu" TInteger)
  |> print_result;
  [%expect {| None |}]

(* ========================================================================== *)
(* find_matching_distr: change of variable but not precise *)

let k = var_e "k" TBoolean
let m = var_e "m" TBoolean
let v = var_e ~qualifier:VarConditioning "v" TBoolean
let ber25 = BernoulliF 0.25

(* When looking for a match with UNIF-TRANS a change of variable may be needed.
   It can always happen with a quantified variable, but not with a owned
   variable when the distribution being matched is not precise (eg. a
   conditioning). *)
let%expect_test "UNIF-TRANS not precise, program variable" =
  let p0 = Star [ aoat (Dist (k, flip)); aoat (Dist (m, ber25)) ] |> aoat in
  find_matching ~allow_own_var_change:false
    ~lambda:[ Solver.State_t.QIConditioning ("v", ber25) ]
    p0 (binop Xor k m) flip
  |> print_result;
  [%expect {| None |}]

(* Same, but the change of variable is on a quantified variable, which is
   allowed even when the distribution is not precise. *)
let%expect_test "UNIF-TRANS not precise, universal variable" =
  let p0 = Star [ aoat (Dist (k, flip)); aoat (Dist (m, ber25)) ] |> aoat in
  find_matching ~allow_own_var_change:false
    ~lambda:[ Solver.State_t.QIConditioning ("v", ber25) ]
    p0 (binop Xor k v) flip
  |> print_result;
  [%expect
    {|
    matched: DMDist ((k ⊕ v), Ber(0.50))
    frame: m ~ Ber(0.25)
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: push-forward

   test_push_forward.ml has the unit tests for the rule itself; these check how
   it reaches the search -- that it is tried last, that a Conditioning leaf
   only accepts an injective function, and what it does with the goal's evar. *)

let mu123 = dist_var "mu123" (TPair (TBoolean, TIntegerBounded (BConst 10)))

let%expect_test "the goal's evar is instantiated to the push-forward" =
  (* P owns the pair, Q asks for the second component alone under an evar. *)
  let p0 = aoat (Dist (pair12, mu123)) in
  find_matching p0 x2 (mk_dist_evar "nu" (TIntegerBounded (BConst 10)))
  |> print_result;
  [%expect
    {|
    matched: DMDist (x2, marginal(mu123)[1])
    frame:
    unifiers: [nu := marginal(mu123)[1]]
    |}]

let%expect_test "with push_forward off, the same goal finds nothing" =
  let p0 = aoat (Dist (pair12, mu123)) in
  find_matching ~push_forward:false p0 x2
    (mk_dist_evar "nu" (TIntegerBounded (BConst 10)))
  |> print_result;
  [%expect {| None |}]

let%expect_test "the push-forward is tried last, after syntactic equality" =
  (* Both leaves could justify the goal -- x2 ~ U(10) directly, and mu123
     through snd -- and the direct match is the one taken, leaving the pair
     unconsumed. *)
  let p0 =
    Star [ aoat (Dist (pair12, mu123)); aoat (Dist (x2, unif10)) ] |> aoat
  in
  find_matching p0 x2 (mk_dist_evar "nu" (TIntegerBounded (BConst 10)))
  |> print_result;
  [%expect
    {|
    matched: DMDist (x2, U(10))
    frame: (x1 , x2) ~ mu123
    unifiers: [nu := U(10)]
    |}]

let%expect_test "a conditioning is not pushed forward along a projection" =
  (* snd collapses the pair's first component, so the fibres are not
     singletons and C-CONS could not be applied soundly afterwards. The same
     premise as a plain Dist leaf matches (first test above). *)
  let p0 =
    Conditioning { eta = mu123; v = "v12"; p = alias "v12" pair12 } |> aoat
  in
  find_matching p0 x2 (mk_dist_evar "nu" (TIntegerBounded (BConst 10)))
  |> print_result;
  [%expect {| None |}]

let tau101 = TIntegerBounded (BConst 101)
let y1 = var_e "y1" tau101
let y2 = var_e "y2" tau101
let y3 = var_e "y3" tau101
let y123 = pair (pair y1 y2) y3

(* The shape multiparty-sum-bluebell-conditioning-match needs: the goal folds
   two of the three components the premise owns, so the function is neither a
   projection nor injective, and only the push-forward can match it. *)
let%expect_test "push-forward through a fold of two components" =
  let p0 = aoat (Dist (y123, dist_var "mu123" y123.tau)) in
  let target =
    pair y1
      (binop_at Mod tau101 (binop_at Plus tau101 y2 y3) (int_e ~tau:tau101 101))
  in
  find_matching p0 target (mk_dist_evar "nu" (TPair (tau101, tau101)))
  |> print_result;
  [%expect
    {|
    matched: DMDist ((y1 , ((y2 + y3) % 101)), (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101))
    frame:
    unifiers: [nu := (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101)]
    |}]

(* The shape von-neumann-extractor-obiwan needs, and the positive counterpart
   of the projection case above: (+1) is injective, so a Conditioning leaf may
   be pushed along it. The DMConditioning carries P's own eta and how the goal
   reads over its binder, [l + 1] -- relating the two binders is C-CONS's job. *)
let%expect_test "a conditioning is pushed forward along an injective function" =
  let len = var_e "len" TInteger in
  let p0 =
    aoat
      (Conditioning { eta = dist_var "mu" TInteger; v = "l"; p = alias "l" len })
  in
  find_matching p0
    (binop_at Plus TInteger len (int_e 1))
    (mk_dist_evar "nu" TInteger)
  |> print_result;
  [%expect
    {|
    matched: DMConditioning (_, (l + 1))
    frame:
    unifiers: [nu := (#x_pf <- mu; #x_pf + 1)]
    |}]

(* ========================================================================== *)
(* find_matching_distr: through the equations of a conditioning's body

   A conditioning justifies more than its partition expressions: an equation
   |e = r| in its body, with r an invertible function of the binder, is a
   change of variable (C-UNIF-TRANS), and an injective one a push-forward. The
   premise expression is then the binder itself, and the reading r is what the
   match reports. This is what pir-indep needs, in the shape it produces after
   the conditioning over (i0, i1) is instantiated: |q10 = ¬v0|. *)

let q = var_e "q" TBoolean
let c_univ = var_e ~qualifier:VarUniversal "c" TBoolean
let c_prog = var_e "c" TBoolean
let lambda_c = [ Solver.State_t.QIUniversal ("c", TBasic TBoolean) ]

(* [C flip -> v . |q = r|] *)
let cond_q_eq (r : typed_expr) : assertion =
  Conditioning
    { eta = flip; v = "v"; p = Sure (binop_at Equal TBoolean q r) |> aoat }
  |> aoat

let%expect_test "an equation |q = v ⊕ c| matches q through UNIF-TRANS" =
  find_matching ~lambda:lambda_c
    (cond_q_eq (binop Xor v c_univ))
    q
    (mk_dist_evar "?mu" TBoolean)
  |> print_result;
  [%expect
    {|
    matched: DMConditioning (_, (v ⊕ c))
    frame:
    unifiers: [?mu := Ber(0.50)]
    |}]

let%expect_test "an equation |q = ¬v| matches q, with r = ¬v" =
  find_matching (cond_q_eq (unop Not v)) q flip |> print_result;
  [%expect
    {|
    matched: DMConditioning (_, ¬(v))
    frame:
    unifiers: []
    |}]

let%expect_test "a partition expression still reads as the binder itself" =
  find_matching (cond_q_eq v) q flip |> print_result;
  [%expect
    {|
    matched: DMConditioning (_, v)
    frame:
    unifiers: []
    |}]

let%expect_test "an equation that is not injective in v does not match" =
  (* v ∧ c is neither invertible (UNIF-TRANS) nor injective (push-forward) *)
  find_matching ~lambda:lambda_c
    (cond_q_eq (binop And v c_univ))
    q
    (mk_dist_evar "?mu" TBoolean)
  |> print_result;
  [%expect {| None |}]

let%expect_test
    "a change of variable through an unowned program variable is refused" =
  (* c is random here, and nothing in P says how: not a deterministic function
     of v, so neither rule applies -- the shape pir-indep is in before (i0, i1)
     is instantiated, up to the pair. *)
  find_matching (cond_q_eq (binop Xor v c_prog)) q (mk_dist_evar "?mu" TBoolean)
  |> print_result;
  [%expect {| None |}]

let%expect_test
    "a change of variable through an owned program variable is refused too" =
  (* c is owned in P, so OWN-VAR-CHANGE would determinize it against a Dist
     leaf; but the reading is carried into C-CONS as [w = v ⊕ c], where c is
     still random, so w's fibres are not v's. Refused even though the caller
     allows the rule. *)
  let p0 =
    Star [ aoat (Dist (c_prog, ber25)); cond_q_eq (binop Xor v c_prog) ]
  in
  find_matching ~allow_own_var_change:true (aoat p0) q
    (mk_dist_evar "?mu" TBoolean)
  |> print_result;
  [%expect {| None |}]

let%expect_test "the same owned variable is determinized against a Dist leaf" =
  (* Sanity check for the test above: it is the conditioning that refuses the
     rule, not the search as a whole. *)
  let p0 = Star [ aoat (Dist (c_prog, ber25)); aoat (Dist (k, flip)) ] in
  find_matching ~allow_own_var_change:true (aoat p0) (binop Xor k c_prog) flip
  |> print_result;
  [%expect
    {|
    matched: DMDist ((k ⊕ c), Ber(0.50))
    frame: c ~ Ber(0.25)
    unifiers: []
    |}]

let%expect_test "the target may be a function of the equation's side" =
  (* |x1 = v ⊕ c| justifies ¬x1: the reading is ¬(v ⊕ c), still invertible *)
  let p0 =
    Conditioning
      {
        eta = flip;
        v = "v";
        p = Sure (binop_at Equal TBoolean x1 (binop Xor v c_univ)) |> aoat;
      }
    |> aoat
  in
  find_matching ~lambda:lambda_c p0 (unop Not x1) flip |> print_result;
  [%expect
    {|
    matched: DMConditioning (_, ¬((v ⊕ c)))
    frame:
    unifiers: []
    |}]
