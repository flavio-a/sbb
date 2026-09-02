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

(* ========================================================================== *)
(* are_expr_equal *)

let print_bool (b : bool) = Bool.to_string b |> Stdlib.print_endline

let%expect_test "eta-expansion: (fst q, snd q) is recognized equal to q" =
  let q = mk_id "q" (TPair (TBoolean, TIntegerBounded 10)) in
  let fst_q = { expr = Unop (First, q); tau = TBoolean } in
  let snd_q = { expr = Unop (Second, q); tau = TIntegerBounded 10 } in
  are_expr_equal (pair fst_q snd_q) q |> print_bool;
  [%expect {| true |}]

let%expect_test "unrelated opaque pairs are not equal" =
  let p = mk_id "p" (TPair (TBoolean, TBoolean)) in
  let q = mk_id "q" (TPair (TBoolean, TBoolean)) in
  are_expr_equal p q |> print_bool;
  [%expect {| false |}]

(* ========================================================================== *)
(* find_matching_distr_equality: pair-split fallback *)

let x1 = mk_id "x1" TBoolean
let x2 = mk_id "x2" (TIntegerBounded 10)
let e = pair x1 x2
let mu1 = BernoulliF 0.5
let mu2 = Uniform 10

(* Matches whatever expression the current search level is targeting, the same
   way find_matching_distr's top-level builder does, minus UNIF-TRANS (which
   needs a Z3 [ctx]; exercised in the find_matching_distr tests below). *)
let matches_e (target : typed_expr) (e1 : typed_expr) (_ : distribution) : bool
    =
  are_expr_equal e1 target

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

let print_result (result : (distr_match * assertion list * unifier list) option)
    : unit =
  match result with
  | None -> Stdlib.print_endline "None"
  | Some (dm, rest, unifiers) ->
      Stdlib.Printf.printf "%s\nrest: %s\nunifiers: [%s]\n"
        (string_of_distr_match dm)
        (Ir.Printer.string_of_assertion (Star rest |> aoat))
        (List.map unifiers ~f:string_of_unifier |> String.concat ~sep:"; ")

let%expect_test "pair-split matches a ground IndepProd against separate P facts"
    =
  let p0 = Star [ aoat (Dist (x1, mu1)); aoat (Dist (x2, mu2)) ] |> aoat in
  find_matching_distr_equality ~make_matches:matches_e ~evar_split_budget:1 p0 e
    (IndepProd (mu1, mu2))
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
  let p0 = Star [ aoat (Dist (x1, mu1)); aoat (Dist (x2, mu2)) ] |> aoat in
  find_matching_distr_equality ~make_matches:matches_e ~evar_split_budget:1 p0 e
    (mk_dist_evar "?mu" (TPair (TBoolean, TIntegerBounded 10)))
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , x2{1}), Ber(0.50) ⊗ U(10))
    rest:
    unifiers: [?mu := Ber(0.50) ⊗ U(10)]
    |}]

(* [evar_split_budget:0] refuses to resolve a bare existential mu -- this is
   how the top-level [~evar_split_budget:1] call sites bound the depth of
   existential-driven splitting: passing [false] models being already nested
   inside another pair-split's own sub-search. *)
let%expect_test "evar_split_budget:0 refuses an unresolved existential mu" =
  let p0 = Star [ aoat (Dist (x1, mu1)); aoat (Dist (x2, mu2)) ] |> aoat in
  find_matching_distr_equality ~make_matches:matches_e ~evar_split_budget:0 p0 e
    (mk_dist_evar "?mu" (TPair (TBoolean, TIntegerBounded 10)))
  |> print_result;
  [%expect {| None |}]

(* The depth limit in practice: P owns x1, x2 and x3 all separately, and the
   goal is a doubly-nested existential pair (x1, (x2, x3)) ~ ?mu. Resolving
   this needs TWO levels of existential-driven splitting (one for the outer
   pair, one for (x2, x3) once fst/snd projections reach it) -- but every
   recursive search find_matching_distr_pair_split does internally passes
   ~evar_split_budget:0, so the second level is refused and the whole match
   fails, even though P could in principle supply everything. This is the
   documented residual limitation from bounding the merge_and_dist ↔
   pair-split oscillation (see the comment on find_matching_distr_pair_split)
   -- not a case this implementation is expected to solve. *)
let%expect_test
    "depth limit: a doubly-nested existential pair is not split two levels deep"
    =
  let x3 = mk_id "x3" TBoolean in
  let mu3 = BernoulliF 0.25 in
  let p0 =
    Star [ aoat (Dist (x1, mu1)); aoat (Dist (x2, mu2)); aoat (Dist (x3, mu3)) ]
    |> aoat
  in
  let e_nested = pair x1 (pair x2 x3) in
  find_matching_distr_equality
    ~make_matches:(fun _ e1 _ -> are_expr_equal e1 e_nested)
    ~evar_split_budget:1 p0 e_nested
    (mk_dist_evar "?mu_outer" e_nested.tau)
  |> print_result;
  [%expect {| None |}]

let%expect_test "pair-split fails if only one component is owned by P" =
  let p0 = aoat (Dist (x1, mu1)) in
  find_matching_distr_equality ~make_matches:matches_e ~evar_split_budget:1 p0 e
    (IndepProd (mu1, mu2))
  |> print_result;
  [%expect {| None |}]

let%expect_test "pair-split leaves unrelated *-conjuncts in the leftover" =
  let other = mk_id "y" TBoolean in
  let p0 =
    Star
      [
        aoat (Dist (x1, mu1));
        aoat
          (Sure { expr = Id (Option.value_exn (is_id other)); tau = TBoolean });
        aoat (Dist (x2, mu2));
      ]
    |> aoat
  in
  find_matching_distr_equality ~make_matches:matches_e ~evar_split_budget:1 p0 e
    (IndepProd (mu1, mu2))
  |> print_result;
  [%expect
    {|
    DMDist ((x1{1} , x2{1}), Ber(0.50) ⊗ U(10))
    rest: |y{1}|
    unifiers: []
    |}]

(* ========================================================================== *)
(* find_matching_distr: UNIF-TRANS reaches inside a pair-split half *)

let ctx = Z3.mk_context []

(* The half of a pair-split is searched with the caller's matching policy, not
   with bare syntactic equality, so UNIF-TRANS applies to it: P owns d, and the
   goal's [snd] is ¬d, which is an invertible function of d. This is the shape
   that shows up in test-inputs/temp/ot-indep-fixed-half-1-1 after a
   conditioning is instantiated. *)
let%expect_test "a pair-split half is matched through UNIF-TRANS" =
  let d = mk_id "d" TBoolean in
  let not_d = { expr = Unop (Not, d); tau = TBoolean } in
  let p0 = Star [ aoat (Dist (x2, mu2)); aoat (Dist (d, mu1)) ] |> aoat in
  find_matching_distr ~match_precise:true ctx [] [] p0 (pair x2 not_d)
    (IndepProd (mu2, mu1))
  |> print_result;
  [%expect
    {|
    DMDist ((x2{1} , ¬(d{1})), U(10) ⊗ Ber(0.50))
    rest:
    unifiers: []
    |}]
