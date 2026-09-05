open Ir.Types
open Ir.Program_states
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Solver.Match_distributions
open Solver.Unifiers
open Base

let mk_id (id : string) (tau : basic_var_type) : typed_expr =
  {
    expr =
      Id
        {
          id;
          idx = None;
          tau = { var_type = TBasic tau; qualifier = VarProgram };
        };
    tau;
  }

let mk_dist_evar (id : string) (tau : basic_var_type) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau; qualifier = VarExistential };
    }

let pair (a : typed_expr) (b : typed_expr) : typed_expr =
  { expr = Binop (Comma, a, b); tau = TPair (a.tau, b.tau) }

let x1 = mk_id "x1" TBoolean
let x2 = mk_id "x2" (TIntegerBounded 10)
let pair12 = pair x1 x2
let flip = BernoulliF 0.5
let unif10 = Uniform 10
let ctx = Z3.mk_context []

let string_of_distr_match (dm : distr_match) : string =
  match dm with
  | DMDist (e, mu) ->
      Printf.sprintf "DMDist (%s, %s)"
        (Ir.Printer.string_of_expr e)
        (show_distribution mu)
  | DMConditioning _ -> "DMConditioning _"

let string_of_unifier (u : unifier) : string =
  match u with
  | UEDistr (x, mu) -> Printf.sprintf "%s := %s" x.id (show_distribution mu)
  | UEBasicV (x, v) -> Printf.sprintf "%s := %s" x.id (show_value v)
  | UEBasicI (x, y) -> Printf.sprintf "%s := %s" x.id y.id

(* A push-forward's binder is drawn from the global fresh-name counter, so
   printing it verbatim would pin these expectations to how many names the rest
   of the test library happened to draw first. "#x_pf@7" prints as "#x_pf". *)
let erase_pf_counter (s : string) : string =
  match String.split_on_chars s ~on:[ '@' ] with
  | [] -> s
  | first :: rest ->
      List.fold rest ~init:(first, first) ~f:(fun (acc, prev) chunk ->
          if String.is_suffix prev ~suffix:"#x_pf" then
            (acc ^ String.lstrip chunk ~drop:Char.is_digit, chunk)
          else (acc ^ "@" ^ chunk, chunk))
      |> fst

let print_result (result : (distr_match * assertion list * unifier list) option)
    : unit =
  (match result with
    | None -> "None"
    | Some (dm, rest, unifiers) ->
        Stdlib.Printf.sprintf "%s\nrest: %s\nunifiers: [%s]"
          (string_of_distr_match dm)
          (Ir.Printer.string_of_assertion (Star rest |> aoat))
          (List.map unifiers ~f:string_of_unifier |> String.concat ~sep:"; "))
  |> erase_pf_counter |> Stdlib.print_endline

(* ========================================================================== *)
(* find_matching_distr: pair-split fallback *)

let%expect_test "pair-split matches a ground IndepProd against separate P facts"
    =
  let p0 = Star [ aoat (Dist (x1, flip)); aoat (Dist (x2, unif10)) ] |> aoat in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 pair12
    (IndepProd (flip, unif10))
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , x2{1}), Ber(0.50) ⊗ U(10))
    rest:
    unifiers: []
    |}]

let%expect_test
    "pair-split instantiates an unresolved existential mu to the matched \
     IndepProd" =
  let p0 = Star [ aoat (Dist (x1, flip)); aoat (Dist (x2, unif10)) ] |> aoat in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 pair12
    (mk_dist_evar "?mu" (TPair (TBoolean, TIntegerBounded 10)))
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , x2{1}), Ber(0.50) ⊗ U(10))
    rest:
    unifiers: [?mu := Ber(0.50) ⊗ U(10)]
    |}]

(* P owns x1, x2 and x3 all separately, and the goal is a doubly-nested
   existential pair (x1, (x2, x3)) ~ ?mu_outer. Resolving this needs TWO
   levels of existential-driven splitting (one for the outer pair, one for
   (x2, x3) once fst/snd projections reach it) -- and since the recursion is
   structurally decreasing on the TYPE of the searched expression rather than
   on the expression itself (see the comment on
   find_matching_distr_pair_split), there is no budget capping how many
   levels it can go, so both levels fire and the whole match succeeds:
   ?mu_outer resolves to the IndepProd of all three, with nothing left over. *)
let%expect_test "a doubly-nested existential pair is split all the way down" =
  let x3 = mk_id "x3" TBoolean in
  let mu3 = BernoulliF 0.25 in
  let p0 =
    Star
      [
        aoat (Dist (x1, flip)); aoat (Dist (x2, unif10)); aoat (Dist (x3, mu3));
      ]
    |> aoat
  in
  let e_nested = pair x1 (pair x2 x3) in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0
    e_nested
    (mk_dist_evar "?mu_outer" e_nested.tau)
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , (x2{1} , x3{1})), Ber(0.50) ⊗ U(10) ⊗ Ber(0.25))
    rest:
    unifiers: [?mu_outer := Ber(0.50) ⊗ U(10) ⊗ Ber(0.25)]
    |}]

let%expect_test "pair-split fails if only one component is owned by P" =
  let p0 = aoat (Dist (x1, flip)) in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 pair12
    (IndepProd (flip, unif10))
  |> print_result;
  [%expect {| None |}]

let%expect_test "pair-split leaves unrelated *-conjuncts in the leftover" =
  let other = mk_id "y" TBoolean in
  let p0 =
    Star
      [
        aoat (Dist (x1, flip));
        aoat
          (Sure { expr = Id (Option.value_exn (is_id other)); tau = TBoolean });
        aoat (Dist (x2, unif10));
      ]
    |> aoat
  in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 pair12
    (IndepProd (flip, unif10))
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , x2{1}), Ber(0.50) ⊗ U(10))
    rest: |y{1}|
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: UNIF-TRANS reaches inside a pair-split half *)

(* The half of a pair-split is searched with the caller's matching policy, not
   with bare syntactic equality, so UNIF-TRANS applies to it: P owns d, and the
   goal's [snd] is ¬d, which is an invertible function of d. This is the shape
   that shows up in test-inputs/temp/ot-indep-fixed-half-1-1 after a
   conditioning is instantiated. *)
let%expect_test "a pair-split half is matched through UNIF-TRANS" =
  let d = mk_id "d" TBoolean in
  let not_d = { expr = Unop (Not, d); tau = TBoolean } in
  let p0 = Star [ aoat (Dist (x2, unif10)); aoat (Dist (d, flip)) ] |> aoat in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0
    (pair x2 not_d)
    (IndepProd (unif10, flip))
  |> print_result;
  [%expect
    {|
    DMDist ((x2{1} , ¬(d{1})), U(10) ⊗ Ber(0.50))
    rest:
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: change of variable but not precise *)

let k = mk_id "k" TBoolean
let m = mk_id "m" TBoolean
let xor k m = { expr = Binop (Xor, k, m); tau = TBoolean }

let v : typed_expr =
  {
    expr =
      Id
        {
          id = "v";
          idx = None;
          tau = { var_type = TBasic TBoolean; qualifier = VarConditioning };
        };
    tau = TBoolean;
  }

let ber25 = BernoulliF 0.25

(* When looking for a match with UNIF-TRANS a change of variable may be needed.
   It can always happen with a quantified variable, but not with a owned
   variable when the distribution being matched is not precise (eg. a
   conditioning). *)
let%expect_test "UNIF-TRANS not precise, program variable" =
  let p0 = Star [ aoat (Dist (k, flip)); aoat (Dist (m, ber25)) ] |> aoat in
  find_matching_distr ~push_forward:true ~match_precise:false ctx
    [ Solver.State_t.QIConditioning ("v", ber25) ]
    [] p0 (xor k m) flip
  |> print_result;
  [%expect {| None |}]

(* When looking for a match with UNIF-TRANS a change of variable may be needed.
   It can always happen with a quantified variable, but not with a owned
   variable when the distribution being matched is not precise (eg. a
   conditioning). *)
let%expect_test "UNIF-TRANS not precise, universal variable" =
  let p0 = Star [ aoat (Dist (k, flip)); aoat (Dist (m, ber25)) ] |> aoat in
  find_matching_distr ~push_forward:true ~match_precise:false ctx
    [ Solver.State_t.QIConditioning ("v", ber25) ]
    [] p0 (xor k v) flip
  |> print_result;
  [%expect
    {|
    DMDist ((k{1} ⊕ v), Ber(0.50))
    rest: m{1} ~ Ber(0.25)
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: push-forward

   Match_push_forward has the unit tests for the rule itself; these check how
   it reaches the search -- that it is tried last, that a Conditioning leaf
   only accepts an injective function, and what it does with the goal's evar. *)

let mu123 : distribution =
  Id
    {
      id = "mu123";
      idx = None;
      tau =
        {
          var_type = TDistribution (TPair (TBoolean, TIntegerBounded 10));
          qualifier = VarUniversal;
        };
    }

let%expect_test "the goal's evar is instantiated to the push-forward" =
  (* P owns the pair, Q asks for the second component alone under an evar. *)
  let p0 = aoat (Dist (pair12, mu123)) in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 x2
    (mk_dist_evar "nu" (TIntegerBounded 10))
  |> print_result;
  [%expect
    {|
    DMDist (x2{1}, (#x_pf <- mu123; snd(#x_pf)))
    rest:
    unifiers: [nu := (#x_pf <- mu123; snd(#x_pf))]
    |}]

let%expect_test "with push_forward off, the same goal finds nothing" =
  let p0 = aoat (Dist (pair12, mu123)) in
  find_matching_distr ~push_forward:false ~match_precise:true ctx [] [] p0 x2
    (mk_dist_evar "nu" (TIntegerBounded 10))
  |> print_result;
  [%expect {| None |}]

let%expect_test "the push-forward is tried last, after syntactic equality" =
  (* Both leaves could justify the goal -- x2 ~ U(10) directly, and mu123
     through snd -- and the direct match is the one taken, leaving the pair
     unconsumed. *)
  let p0 =
    Star [ aoat (Dist (pair12, mu123)); aoat (Dist (x2, unif10)) ] |> aoat
  in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 x2
    (mk_dist_evar "nu" (TIntegerBounded 10))
  |> print_result;
  [%expect
    {|
    DMDist (x2{1}, U(10))
    rest: (x1{1} , x2{1}) ~ mu123
    unifiers: [nu := U(10)]
    |}]

let%expect_test "a conditioning is not pushed forward along a projection" =
  (* snd collapses the pair's first component, so the fibres are not
     singletons and C-CONS could not be applied soundly afterwards. The same
     premise as a plain Dist leaf matches (first test above). *)
  let p0 =
    Conditioning { eta = mu123; v = "v12"; exprs = [ pair12 ]; p = pure_true }
    |> aoat
  in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 x2
    (mk_dist_evar "nu" (TIntegerBounded 10))
  |> print_result;
  [%expect {| None |}]

let tau101 = TIntegerBounded 101
let y1 = mk_id "y1" tau101
let y2 = mk_id "y2" tau101
let y3 = mk_id "y3" tau101
let y123 = pair (pair y1 y2) y3

let mu_uvar (id : string) (tau : basic_var_type) : distribution =
  Id
    {
      id;
      idx = None;
      tau = { var_type = TDistribution tau; qualifier = VarUniversal };
    }

(* The shape multiparty-sum-bluebell-conditioning-match needs: the goal folds
   two of the three components the premise owns, so the function is neither a
   projection nor injective, and only the push-forward can match it. *)
let%expect_test "push-forward through a fold of two components" =
  let p0 = aoat (Dist (y123, mu_uvar "mu123" y123.tau)) in
  let target =
    pair y1
      {
        expr =
          Binop
            ( Mod,
              { expr = Binop (Plus, y2, y3); tau = tau101 },
              { expr = ValI 101; tau = tau101 } );
        tau = tau101;
      }
  in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0 target
    (mk_dist_evar "nu" (TPair (tau101, tau101)))
  |> print_result;
  [%expect
    {|
    DMDist ((y1{1} , ((y2{1} + y3{1}) % 101)), (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101))
    rest:
    unifiers: [nu := (#x_pf <- mu123; fst(fst(#x_pf)) , snd(fst(#x_pf)) + snd(#x_pf) % 101)]
    |}]

(* The shape von-neumann-extractor-obiwan needs, and the positive counterpart
   of the projection case above: (+1) is injective, so a Conditioning leaf may
   be pushed along it. The DMConditioning carries P's own eta -- reconciling it
   with the Bind now in Q is C-CONS's job. *)
let%expect_test "a conditioning is pushed forward along an injective function" =
  let len = mk_id "len" TInteger in
  let mu = mu_uvar "mu" TInteger in
  let p0 =
    aoat (Conditioning { eta = mu; v = "l"; exprs = [ len ]; p = pure_true })
  in
  let len_plus_1 =
    {
      expr = Binop (Plus, len, { expr = ValI 1; tau = TInteger });
      tau = TInteger;
    }
  in
  find_matching_distr ~push_forward:true ~match_precise:true ctx [] [] p0
    len_plus_1
    (mk_dist_evar "nu" TInteger)
  |> print_result;
  [%expect
    {|
    DMConditioning _
    rest:
    unifiers: [nu := (#x_pf <- mu; #x_pf + 1)]
    |}]
