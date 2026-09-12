(** C-CONS after a match through a conditioning's body: the goal's binder is
    related to P's by a hypothesis [[w = r]] in Γ, which the normalizing steps
    then substitute. See [Steps_spec.C_cons.c_cons_inner]. *)

open Ir.Types
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Solver.State_t
open Solver.Step_output_monad
open Base
open Test_common.Build
open Solver_fixtures
module Show = Test_common.Show

let flip = BernoulliF 0.5
let q = var_e "q" TBoolean
let m = var_e "m" TBoolean
let v = var_e ~qualifier:VarConditioning "v" TBoolean
let c = var_e ~qualifier:VarUniversal "c" TBoolean
let lambda_c = [ QIUniversal ("c", TBasic TBoolean) ]
let dist e mu = Dist (e, mu) |> aoat
let sure_eq a b = Sure (binop_at Equal TBoolean a b) |> aoat
let cond eta v p = Conditioning { eta; v; p } |> aoat

let goal ?(lambda = []) ~(p : assertion) ~(q : assertion) () : goal =
  { prog_vars = []; lambda; gamma = []; p; q }

(* The fresh binder's number comes from a global counter, so it depends on
   what the rest of the test binary drew first: printed as [@N]. *)
let stabilize (s : string) : string =
  let n = String.length s in
  let buf = Buffer.create n in
  let rec go i =
    if i >= n then ()
    else if Char.equal s.[i] '@' && i + 1 < n && Char.is_digit s.[i + 1] then (
      let j = ref (i + 1) in
      while !j < n && Char.is_digit s.[!j] do
        Int.incr j
      done;
      Buffer.add_string buf "@N";
      go !j)
    else (
      Buffer.add_char buf s.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents buf

(* One goal-directed step, then the state it leaves and the normalized states
   that follow, so that the hypothesis and its consumption both show. *)
let print_step_and_normalized (state : goal) : unit =
  match
    Solver.Solve_steps.make_step_q ~push_forward:true ctx state
      default_step_info
  with
  | Unsolvable reason -> show_failure_reason reason |> Show.line
  | Progress (state', _) ->
      Show.line "--- after the step ---";
      Solver.Printer.string_of_goal state' |> stabilize |> Show.line;
      let normalized =
        Solver.Normalizing_steps.apply_normalizing_steps state'
      in
      (* No goal left means the normalizing steps closed it *)
      if List.is_empty normalized then Show.line "--- normalized: solved ---"
      else
        List.iteri normalized ~f:(fun i s ->
            Printf.sprintf "--- normalized %d ---" i |> Show.line;
            Solver.Printer.string_of_goal s |> stabilize |> Show.line)

let%expect_test "a match through |q = v ⊕ c| relates the binders by w = v ⊕ c" =
  (* Star-level goal, so the match goes through C-UNIT-R and C-CONS rather
     than discharging the conjunct outright. Once normalized, [vq := v ⊕ c]
     has closed the first conjunct, and P's own [|m = v|] has been rewritten
     into the second. *)
  goal ~lambda:lambda_c
    ~p:(cond flip "v" (Star [ sure_eq q (binop Xor v c); sure_eq m v ] |> aoat))
    ~q:(Star [ dist q flip; dist m flip ] |> aoat)
    ()
  |> print_step_and_normalized;
  [%expect
    {|
    --- after the step ---
    Lambda:
      ∀ c : Bool
      C v <- Ber(0.50)
      ∀ vq@N : Bool
    Gamma:
      vq@N = v ⊕ c
    P: |(q{1} = (v ⊕ c))| * |(m{1} = v)|
    Q: |(q{1} = vq@N)| * m{1} ~ Ber(0.50)
    --- normalized 0 ---
    Lambda:
      C v <- Ber(0.50)
    Gamma:

    P:  * |true|
    Q: v ~ Ber(0.50)
    |}]

let%expect_test "the goal's binder is made fresh, also w.r.t. P's" =
  (* Q conditions on a v of its own, as inputs routinely do. *)
  goal ~lambda:lambda_c
    ~p:(cond flip "v" (sure_eq q (binop Xor v c)))
    ~q:(cond flip "v" (sure_eq q v))
    ()
  |> print_step_and_normalized;
  [%expect
    {|
    --- after the step ---
    Lambda:
      ∀ c : Bool
      C v <- Ber(0.50)
      ∀ v@N : Bool
    Gamma:
      v@N = v ⊕ c
    P: |(q{1} = (v ⊕ c))|
    Q: |(q{1} = v@N)|
    --- normalized: solved ---
    |}]

let%expect_test "a push-forward through a conditioning goes the same way" =
  (* The shape von-neumann-extractor-obiwan needs: Q's binder is l + 1, and
     its distribution the push-forward of P's. Neither is checked again here;
     the hypothesis carries the relation. *)
  let len = var_e "len" TInteger in
  let l = var_e ~qualifier:VarConditioning "l" TInteger in
  let mu = dist_var "mu" TInteger in
  let nu = dist_var ~qualifier:VarExistential "?nu" TInteger in
  goal
    ~lambda:[ QIExistential ("?nu", TDistribution TInteger) ]
    ~p:(cond mu "l" (sure_eq l len))
    ~q:
      (Star [ dist (binop_at Plus TInteger len (int_e 1)) nu; dist m flip ]
      |> aoat)
    ()
  |> print_step_and_normalized;
  [%expect
    {|
    --- after the step ---
    Lambda:
      ∃ ?nu : Distr(Int)
      C l <- mu
      ∀ vq@N : Int
    Gamma:
      vq@N = l + 1
    P: |(l = len{1})|
    Q: |(vq@N = (len{1} + 1))| * m{1} ~ Ber(0.50)
    --- normalized 0 ---
    Lambda:

    Gamma:

    P:  * |true|
    Q: m{1} ~ Ber(0.50)
    |}]
