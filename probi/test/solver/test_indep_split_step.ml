open Ir.Types
open Ir.Distribution
open Ir.Assertions
open Solver.State_t
open Solver.Indep_split_step
open Base
open Test_common.Build
open Solver_fixtures
module Show = Test_common.Show

let x1 = var_e "x1" TBoolean
let x2 = var_e "x2" (TIntegerBounded (BConst 10))
let x3 = var_e "x3" TBoolean
let flip = BernoulliF 0.5
let unif10 = Uniform (BConst 10)
let dist e mu = Dist (e, mu) |> aoat

(** The evar a goal [E ~ ?mu] carries, together with its Λ entry. *)
let evar (name : string) (tau : basic_var_type) =
  ( dist_var ~qualifier:VarExistential name tau,
    QIExistential (name, TDistribution tau) )

let goal ~(lambda : quantified_identifier list) ~(p : assertion)
    ~(q : assertion) : goal =
  { prog_vars = []; lambda; gamma = []; p; q }

(* The first half of a split is named [!mu_split] outright; the second has to
   avoid it, so [fresh_name] draws from its global counter, and the number in
   that [!mu_split@N] depends on how many names every other test in this binary
   happened to draw first. Renumber them per candidate, so these expectations
   pin the shape of the split and not the order the test suite runs in. *)
let stabilize_fresh_names (s : string) : string =
  let prefix = "!mu_split@" in
  let plen = String.length prefix in
  let n = String.length s in
  let seen : (string, int) Hashtbl.t = Hashtbl.create (module String) in
  let buf = Buffer.create n in
  let rec go i =
    if i >= n then ()
    else if i + plen <= n && String.equal (String.sub s ~pos:i ~len:plen) prefix
    then (
      let j = ref (i + plen) in
      while !j < n && Char.is_digit s.[!j] do
        Int.incr j
      done;
      let name = String.sub s ~pos:i ~len:(!j - i) in
      let k =
        Hashtbl.find_or_add seen name ~default:(fun () -> Hashtbl.length seen)
      in
      Buffer.add_string buf (prefix ^ Int.to_string k);
      go !j)
    else (
      Buffer.add_char buf s.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents buf

(* The candidates are printed as whole goals: what these tests are about is
   where the two fresh evars land in Λ and what Q becomes once the unifier is
   applied, and neither reads without the other. *)
let print_alternatives ?(guard : guard = guard_both) (state : goal) : unit =
  match make_step_q_alternatives ~guard ctx state with
  | [] -> Show.line "no alternatives"
  | alternatives ->
      List.iteri alternatives ~f:(fun i alternative ->
          Printf.sprintf "--- alternative %d ---" i |> Show.line;
          match alternative Solver.Step_output_monad.default_step_info with
          | Solver.Step_output_monad.Unsolvable reason ->
              show_failure_reason reason |> Show.line
          | Progress (state', info) ->
              (* Goal, unifiers and introduced evars renumbered together, so a
                 name reads the same in all three. *)
              Printf.sprintf "%s\nunifiers: [%s]\nintroduced: [%s]"
                (Solver.Printer.string_of_goal state')
                (List.map info.unifiers ~f:string_of_unifier
                |> String.concat ~sep:", ")
                (List.map info.introduced
                   ~f:(fun { Solver.Step_output_monad.qi; anchor } ->
                     show_quantified_identifier qi ^ " before " ^ anchor)
                |> String.concat ~sep:", ")
              |> stabilize_fresh_names |> Show.line)

(* ========================================================================== *)
(* make_step_q_alternatives *)

let%expect_test "a pair-typed evar splits, with the halves quantified before it"
    =
  let mu, qi = evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  goal ~lambda:[ qi ]
    ~p:(Star [ dist x1 flip; dist x2 unif10 ] |> aoat)
    ~q:(dist (pair x1 x2) mu)
  |> print_alternatives;
  [%expect
    {|
    --- alternative 0 ---
    Lambda:
      ∃ !mu_split : Distr(Bool)
      ∃ !mu_split@0 : Distr(Int[10])
      ∃ ?mu : Distr((Bool, Int[10]))
    Gamma:

    P: x1 ~ Ber(0.50) * x2 ~ U(10)
    Q: (x1 , x2) ~ !mu_split ⊗ !mu_split@0
    unifiers: [?mu := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr(Int[10]) before ?mu, ∃ !mu_split : Distr(Bool) before ?mu]
    |}]

(* The capability the match-level pair split used to provide, now reached this
   way: the guard probes each projection with the ordinary search, so a half
   that only matches through UNIF-TRANS still lets the split fire. P owns d, and
   the goal's [snd] is ¬d, an invertible function of it. This is the shape
   test-inputs/temp/ot-indep-fixed-half-1-1 produces after a conditioning is
   instantiated; without it the goal falls through to the SMT fallback, where a
   precise goal at that scale does not terminate in reasonable time. *)
let%expect_test "a half reachable only through UNIF-TRANS still splits" =
  let d = var_e "d" TBoolean in
  let mu, qi = evar "?mu" (TPair (TIntegerBounded (BConst 10), TBoolean)) in
  goal ~lambda:[ qi ]
    ~p:(Star [ dist x2 unif10; dist d flip ] |> aoat)
    ~q:(dist (pair x2 (unop Not d)) mu)
  |> print_alternatives;
  [%expect
    {|
    --- alternative 0 ---
    Lambda:
      ∃ !mu_split : Distr(Int[10])
      ∃ !mu_split@0 : Distr(Bool)
      ∃ ?mu : Distr((Int[10], Bool))
    Gamma:

    P: x2 ~ U(10) * d ~ Ber(0.50)
    Q: (x2 , ¬(d)) ~ !mu_split ⊗ !mu_split@0
    unifiers: [?mu := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr(Bool) before ?mu, ∃ !mu_split : Distr(Int[10]) before ?mu]
    |}]

let%expect_test "the guard refuses when P owns only one half" =
  let mu, qi = evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  goal ~lambda:[ qi ] ~p:(dist x1 flip) ~q:(dist (pair x1 x2) mu)
  |> print_alternatives;
  [%expect {| no alternatives |}]

(* The same goal is the one guard_either exists for: a half the search cannot
   justify does not have to sink the whole split. Sound here for the same
   reason it is in multiparty-sum-bluebell -- the split only asserts that the
   halves are independent -- but it leaves x2 ~ ?mu_split@1 for the rest of the
   solver, which is why it is not the default. *)
let%expect_test "guard_either splits on one matched half" =
  let mu, qi = evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  goal ~lambda:[ qi ] ~p:(dist x1 flip) ~q:(dist (pair x1 x2) mu)
  |> print_alternatives ~guard:guard_either;
  [%expect
    {|
    --- alternative 0 ---
    Lambda:
      ∃ !mu_split : Distr(Bool)
      ∃ !mu_split@0 : Distr(Int[10])
      ∃ ?mu : Distr((Bool, Int[10]))
    Gamma:

    P: x1 ~ Ber(0.50)
    Q: (x1 , x2) ~ !mu_split ⊗ !mu_split@0
    unifiers: [?mu := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr(Int[10]) before ?mu, ∃ !mu_split : Distr(Bool) before ?mu]
    |}]

let%expect_test "guard_either still needs one half to match" =
  let mu, qi = evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  goal ~lambda:[ qi ] ~p:(dist x3 flip) ~q:(dist (pair x1 x2) mu)
  |> print_alternatives ~guard:guard_either;
  [%expect {| no alternatives |}]

let%expect_test "no candidate for a non-pair-typed goal" =
  let mu, qi = evar "?mu" TBoolean in
  goal ~lambda:[ qi ] ~p:(dist x1 flip) ~q:(dist x1 mu) |> print_alternatives;
  [%expect {| no alternatives |}]

let%expect_test "no candidate for a ground distribution" =
  (* Nothing to instantiate. A ground IndepProd is the normalizing step's job,
     and any other ground shape is not this rule's business at all. *)
  goal ~lambda:[]
    ~p:(Star [ dist x1 flip; dist x2 unif10 ] |> aoat)
    ~q:(dist (pair x1 x2) (IndepProd (flip, unif10)))
  |> print_alternatives;
  [%expect {| no alternatives |}];
  goal ~lambda:[]
    ~p:(Star [ dist x1 flip; dist x2 unif10 ] |> aoat)
    ~q:
      (dist (pair x1 x2)
         (dist_var "mu" (TPair (TBoolean, TIntegerBounded (BConst 10)))))
  |> print_alternatives;
  [%expect {| no alternatives |}]

let%expect_test "an evar absent from Lambda is declined, not guessed at" =
  (* Without a position in Λ there is nowhere to put the halves such that
     checks_unifier_deps means anything. *)
  let mu, _ = evar "?mu" (TPair (TBoolean, TIntegerBounded (BConst 10))) in
  goal ~lambda:[]
    ~p:(Star [ dist x1 flip; dist x2 unif10 ] |> aoat)
    ~q:(dist (pair x1 x2) mu)
  |> print_alternatives;
  [%expect {| no alternatives |}]

let%expect_test "one candidate per pair-typed evar conjunct, in Q order" =
  let mu_a, qi_a =
    evar "?mu_a" (TPair (TBoolean, TIntegerBounded (BConst 10)))
  in
  let mu_b, qi_b =
    evar "?mu_b" (TPair (TIntegerBounded (BConst 10), TBoolean))
  in
  goal ~lambda:[ qi_a; qi_b ]
    ~p:(Star [ dist x1 flip; dist x2 unif10; dist x3 flip ] |> aoat)
    ~q:(Star [ dist (pair x1 x2) mu_a; dist (pair x2 x3) mu_b ] |> aoat)
  |> print_alternatives;
  [%expect
    {|
    --- alternative 0 ---
    Lambda:
      ∃ !mu_split : Distr(Bool)
      ∃ !mu_split@0 : Distr(Int[10])
      ∃ ?mu_a : Distr((Bool, Int[10]))
      ∃ ?mu_b : Distr((Int[10], Bool))
    Gamma:

    P: x1 ~ Ber(0.50) * x2 ~ U(10) * x3 ~ Ber(0.50)
    Q: (x1 , x2) ~ !mu_split ⊗ !mu_split@0 * (x2 , x3) ~ ?mu_b
    unifiers: [?mu_a := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr(Int[10]) before ?mu_a, ∃ !mu_split : Distr(Bool) before ?mu_a]
    --- alternative 1 ---
    Lambda:
      ∃ ?mu_a : Distr((Bool, Int[10]))
      ∃ !mu_split : Distr(Int[10])
      ∃ !mu_split@0 : Distr(Bool)
      ∃ ?mu_b : Distr((Int[10], Bool))
    Gamma:

    P: x1 ~ Ber(0.50) * x2 ~ U(10) * x3 ~ Ber(0.50)
    Q: (x1 , x2) ~ ?mu_a * (x2 , x3) ~ !mu_split ⊗ !mu_split@0
    unifiers: [?mu_b := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr(Bool) before ?mu_b, ∃ !mu_split : Distr(Int[10]) before ?mu_b]
    |}]

let%expect_test "a nested pair splits one level per step" =
  (* The successor carries a pair-typed evar of its own, which the search will
     offer again -- bounded by the pair-nesting depth of the type. *)
  let mu, qi =
    evar "?mu" (TPair (TBoolean, TPair (TIntegerBounded (BConst 10), TBoolean)))
  in
  goal ~lambda:[ qi ]
    ~p:(Star [ dist x1 flip; dist x2 unif10; dist x3 flip ] |> aoat)
    ~q:(dist (pair x1 (pair x2 x3)) mu)
  |> print_alternatives;
  [%expect
    {|
    --- alternative 0 ---
    Lambda:
      ∃ !mu_split : Distr(Bool)
      ∃ !mu_split@0 : Distr((Int[10], Bool))
      ∃ ?mu : Distr((Bool, (Int[10], Bool)))
    Gamma:

    P: x1 ~ Ber(0.50) * x2 ~ U(10) * x3 ~ Ber(0.50)
    Q: (x1 , (x2 , x3)) ~ !mu_split ⊗ !mu_split@0
    unifiers: [?mu := !mu_split ⊗ !mu_split@0]
    introduced: [∃ !mu_split@0 : Distr((Int[10], Bool)) before ?mu, ∃ !mu_split : Distr(Bool) before ?mu]
    |}]
