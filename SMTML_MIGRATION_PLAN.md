# Z3 → smtml migration plan

Goal: replace the direct `z3` OCaml bindings with [`smtml`](https://formalsec.github.io/smtml/smtml/index.html)
everywhere in `probi`, without changing solver-observable behavior (proof outcomes on
`test-inputs/`, module `.mli` contracts where reasonably possible).

Work only happens on the `smtml` branch. Each numbered step below is one commit,
authored with `Co-Authored-By: Claude Sonnet 5 <noreply@anthropic.com>` per repo convention.
Steps 1-2 are already done (see their commit messages for detail); this file picks up from there.

## Status so far

- **Step 1** (`f8b8e78`) — characterization tests pinning current Z3-backed `is_invertible`
  verdicts on real `test-inputs/` expressions. This is the regression net for the riskiest
  single function in the port (`invert_functions.ml`); nothing else needs a bespoke test like
  this because everything else is checked by `dune runtest` + `test-all-inputs.sh`.
- **Step 2** (`617ea5b`, partial) — added `smtml >= 0.28` + bumped `z3` to `>= 4.16` in
  `dune-project`/`probi.opam`; added `probi/spike_smtml/spike.ml`, a throwaway program (not
  linked into any library) exercising fresh-symbol/uninterpreted-function application,
  `forall`/`exists`, and `Solver.Batch(Z3_mappings).check`/`model`. Was blocked on z3 4.16.0
  needing `#include <format>` (GCC ≥ 13); the devcontainer base image has since moved past
  Ubuntu jammy for this.
- **Step 2 confirmed unblocked** (2026-08-27): `opam install . --deps-only -y` now succeeds
  against the rebuilt container (smtml 0.30.0, z3 4.16.0 installed); `dune exec
  probi/spike_smtml/spike.exe` still prints the expected `SAT`/`SAT` results; `dune build`
  (whole project) is still green, unsurprising since nothing has switched to smtml yet — the
  existing z3-backed code is untouched and smtml is just an added, unused dependency so far.

## Why "mostly smtencoding/precise_assertions" undersells it

`Z3.context`/`Z3.Solver.solver` values are threaded as explicit function parameters through
almost the whole call graph, not confined to the two libraries the port was expected to touch:

| dune library | files with direct `Z3.*` use |
|---|---|
| `probi/lib/smtencoding` | `smt_utils.ml`, `encode_program_states.ml(.mli)`, `encode_expr.ml`, `encode_distributions.ml`, `quantifiers_utils.ml`, `invert_functions.ml` — all 6 files |
| `probi/lib/precise_assertions` | `leaf_prob_space.ml`, `prob_space.ml`, `prob_space_t.ml`, `search_frame.ml`, `pspace_ordering.ml`, `check_independency.ml` (6 of 9 files; `atoms.ml`/`make_precise_assertion.ml`/nothing else is Z3-free) |
| `probi/lib/solver` | `solve_goal_precise.ml` (real `Solver.push/pop/check/get_model` calls), `solver_search.ml`, `solver_interface.ml`, `solve_steps.ml`, `match_distributions.ml` (these last 4 only carry `Z3.context`/`Z3.Solver.solver` in type signatures — no other API calls) |
| `probi/bin` | `main.ml`, `solve_precise.ml`, `test.ml` — construct the context/solver and set global params |
| `probi/test/smtencoding`, `probi/test/precise_assertions` | `test_utils.ml` (builds `ctx`), `get_inclusion_map.ml`, `test_pspace_le.ml`, `test_make_pspace.ml` |

6 `dune` files declare `z3` in `(libraries ...)` and need it swapped for `smtml`:
`probi/lib/smtencoding/dune`, `probi/lib/precise_assertions/dune`, `probi/bin/dune` (all 3
executable stanzas), `probi/test/smtencoding/dune`, `probi/test/precise_assertions/dune`.

**Practical consequence for commit granularity**: dune fails a library's build if *any* file in
it doesn't compile, and every one of these libraries is consumed by the next one down the
table. That means there is no way to keep `dune build` green at every single-file commit
boundary while going bottom-up — the same tradeoff step 2's commit already documents
explicitly ("Still blocked... this fix doesn't unblock the real build path"). So: commit at
the granularity below (still small, still reviewable, still one logical change each), but
accept that `dune build` (whole project) stays red from the first porting commit until the
`bin/` step lands. Keep that window as short as practical by doing the steps in order without
long gaps, and lean on `dune build probi/lib/<name>` (single-library build) plus
`dune runtest probi/lib/<name>` / `probi/test/<name>` as the per-commit checkpoint instead.

## Architectural differences to design around (not just API renames)

- **No context object.** `smtml`'s `Expr`/`Symbol`/`Ty` constructors and `Solver.Batch(...).create`
  take no `context`-like argument. Every `(ctx : Z3.context)` parameter throughout the 20+
  files above should simply be *dropped*, not translated — this is a real simplification, not
  a 1:1 port. Do this drop in the same commit as the rest of each file's port (don't do it as
  a separate mechanical pass; that would leave things in a confusing partially-typed state for
  longer than necessary).
- **No product/datatype sort — confirmed, not just undocumented.** Read straight from the
  installed `smtml.0.30.0` sources (`ty.ml`, `mappings.ml`, `value.ml`), not just the doc site:
  `Ty.t` (`ty.mli`) has no tuple/record/ADT constructor. `Ty_app` looks superficially promising
  but is the fallback type for an `App` node whose symbol has no declared type — `mappings.ml`
  (the Z3 backend) treats it, `Ty_list`, `Ty_unit`, and `Ty_none` as unsupported in most of the
  encode/decode match arms, and `ty.ml:682` has `| Ty_app -> assert false`. So there is no
  usable compound-sort mechanism against the Z3 backend. **This is the single biggest design
  change in the port**, and it's not optional: `grep -n TPair probi/lib` shows
  `search_frame.ml`'s `get_random_value` recursing on `TPair (tau1, tau2)` to build random pair
  values for frame-inference model search, so pairs are live, not dead code, and must be
  handled for real, not stubbed out.
  Fix: change `encode_typed_expr`'s return shape (currently `Expr.expr * Sort.sort`, one opaque
  SMT term) to an OCaml-level tree that mirrors `basic_var_type`'s shape —
  `type encoded_value = Scalar of Smtml.Expr.t | Pair of encoded_value * encoded_value` — so a
  probi pair is two independent `Smtml.Expr.t` terms carried in an OCaml pair, never fused into
  one SMT term. `First`/`Second` become pure OCaml projections (`Pair (a, _) -> a`); pair
  equality (`Binop Equal` on two `Pair`s) decomposes recursively into
  `Bool.and_ (equal a1 a2) (equal b1 b2)`; `TernaryOp`/ite on two `Pair` operands distributes
  the `ite` into each component recursively. This ripples past `smtencoding`:
  `precise_assertions/*.ml` all assume `accessors_association = (identifier, Z3.Expr.expr)
  Hashtbl.t` — one flat SMT expr per variable — which needs to become
  `(identifier, encoded_value) Hashtbl.t` wherever a program variable can be `TPair`-typed.
  Budget extra time for steps 4-5 and 7-8 accordingly; this is real design work in each of
  those files, not a mechanical rename.
- **No expression substitution.** `expr_intf.ml` (the actual `Expr` signature) has no
  `substitute`/`substitute_one` at all — confirmed by reading the full signature, not inferred
  from a gap in the docs. This matters because `invert_functions.ml`'s `mk_f_inv_constr` builds
  `f` once as a formula with a free symbolic `x`, then gets `f` evaluated at other points via
  `Z3.Expr.substitute_one f expr_x v`. Without substitution, don't build `f` symbolically and
  substitute into it — instead make `f_x : Expr.t -> Expr.t` a closure that re-runs
  `encode_typed_expr` with a resolver mapping `x`'s identifier to the *actual* argument
  expression `v` (i.e. push the substitution up into `encode_typed_expr`'s existing
  `resolve_id` callback, which was already designed for exactly this kind of
  per-call-site resolution — see `encode_expr.ml`'s `encode_typed_expr_accessors`). `f_inv_x`
  needs no such change, since it was already a direct function application, not a
  substitute-into-a-formula pattern.
- **No `mk_fresh_func_decl`.** Already discovered in the step-2 spike: freshness has to come
  from a hand-rolled gensym (counter + string concat) feeding `Symbol.make_const`. Needed by
  `invert_functions.ml` (`f-inv`, `a`/`b` coefficient functions) — put the gensym helper in
  `smt_utils.ml` since that's already the shared-helpers module.
- **No named-tactic simplify.** `Expr.simplify : t -> t` just runs to a fixpoint; there's no
  equivalent of Z3's `Params`-driven `local_ctx`/`push_ite_arith`/`elim_ite`/`blast_distinct`
  knobs that `smt_utils.ml`'s `z3_simplify_finv_expr`/`z3_simplify_bexpr_expr` use. Just call
  plain `Expr.simplify` and lean on the step-1 characterization tests plus
  `test-all-inputs.sh` to catch any resulting behavior/timeout regressions — this affects
  solver performance and formula readability, not soundness, so a regression here shows up as
  a changed `Solved`/`Unsolvable`/timing line, not a wrong proof.
- **Params are attached at `create`, not mutated on a live solver.** `Z3.Params.mk_params` +
  `Solver.set_parameters` (used per-call in `is_invertible`, `search_frame.ml`,
  `pspace_ordering.ml`'s `le`) becomes `Solver.Batch(...).create ~params:(Params.default ()
  |> ...) ()`; since all of these already create a fresh solver per call, this is a
  same-shape swap. `main.ml`'s `Z3.set_global_param "parallel.enable"/"parallel.threads.max"`
  has no obvious global equivalent — `Params.Parallel`/`Num_threads` exist but are per-solver;
  pass them through the single `create` call in `main.ml` instead of a global setter.
- **Model access is by symbol, not by declaration application.** `Z3.Model.get_const_interp`
  (used in `search_frame.ml` to read back indicator-variable assignments) becomes
  `Model.evaluate model indicator_symbol : Value.t option`, then match `Value.True`/`False`
  instead of `Z3.Boolean.is_true`.
- **Sort-kind pattern matching gets simpler.** `Z3.Sort.get_sort_kind` + `Z3enums.INT_SORT`
  comparisons (all over `encode_expr.ml`) go away — `Ty.t` (`Ty_bool`/`Ty_int`/`Ty_real`/...)
  is a plain public variant, so this becomes a normal `match`.

## Step-by-step plan

Each step lists whether it's a good subagent task. Subagents should be pointed at: this file,
`probi/spike_smtml/spike.ml` (API reference), and the specific source files to port; told to
run `dune build probi/lib/<x>` / `dune runtest probi/lib/<x>` (or the relevant `probi/test/<x>`)
as their own checkpoint, and told *not* to touch files outside their assigned layer.

3. **Spike: pair encoding + gensym helper.** Design questions above are now resolved (read
   straight from the installed `smtml.0.30.0` sources: `ty.mli`/`ty.ml`, `expr_intf.ml`,
   `symbol.mli`, `value.mli`, `model.mli`, `params.mli`, `solver_intf.ml` — see the
   architecture section above for what each confirms). What's left for this step is a small
   confirming spike in `probi/spike_smtml/` exercising the `encoded_value = Scalar of Expr.t |
   Pair of encoded_value * encoded_value` shape end-to-end (build a pair, project both sides,
   check pair equality, check an `ite` over two pairs) and the gensym helper
   (`smt_utils`-bound counter + `Symbol.make_const`), so steps 4-6 have working code to copy
   from rather than designing it fresh under review pressure. Not a subagent task — the design
   itself needed interactive judgment; the confirming spike is quick enough to do directly.
4. **(DONE, commit `d521c19`) Port `smt_utils.ml` + `encode_program_states.ml`(.mli).**
   Foundational encoding primitives: sorts, numerals, the pair encoding decided in step 3, the
   simplify helpers. Swap `z3` → `smtml` in `probi/lib/smtencoding/dune`. Checkpoint:
   `dune build probi/lib/smtencoding` will still fail (downstream files in the same library
   aren't ported yet) — that's expected per the granularity note above; there's no finer
   checkpoint available here than getting the two files themselves to typecheck by eye.
   Good subagent task once step 3's decision is written down. Done via a subagent given the
   precise target `.mli` (`encoded_value`, `mk_basic_const`/`mk_var_const` replacing
   `mk_basic_sort`/`get_variable_sort`, `leaves` for flattening pair-typed program variables
   into quantifier bindings) I designed by reading every call site of the old public API first;
   reviewed its diff and confirmed `dune build probi/lib/smtencoding` now fails only in
   `encode_distributions.ml` (the next file, step 5) before committing.
5. **(DONE, commit `3068d1a`) Port `encode_distributions.ml` + `encode_expr.ml`.** Depends on
   step 4's primitives. Checkpoint: still same library, still not buildable alone
   (quantifiers_utils/invert_functions remain). Good subagent task. Done directly rather than
   delegated: `encode_expr.ml`'s `encode_typed_expr` needed real redesign (not just renaming) —
   `Comma` collapses to a plain `Pair` constructor now that a pair isn't a fused SMT term,
   `Equal`/`NotEqual` must recurse via `equal_encoded` since either operand can be a `Pair`,
   `Ty.Relop` has no `Ge`/`Gt` (flip operands onto `Le`/`Lt`), and `Mod` has to go through
   `Ty.Binop.Rem` (Z3's `mk_rem`, truncating) since smtml has no `Binop` reaching Z3's Euclidean
   `mk_mod` — checked this isn't a regression, since `Ir.Expr`'s own concrete interpreter for
   `Mod` already uses truncating `Int.rem`, so this actually fixes a pre-existing mismatch.
   `dune build probi/lib/smtencoding` now fails only in `quantifiers_utils.ml`/
   `invert_functions.ml` (step 6).
6. **(DONE, commit pending) Port `quantifiers_utils.ml` + `invert_functions.ml`.** Depends on
   steps 4-5. Done directly rather than delegated, given how many of the same
   correctness-sensitive judgment calls as step 5 showed up here. `mk_forall_expr`/
   `mk_exists_expr`/`wrap_in_universal_vars`/`wrap_in_exists_state` port mechanically onto
   `Expr.forall`/`Expr.exists` plus the `mk_basic_const`/`mk_var_const`/`leaves` primitives from
   step 4. `invert_functions.ml` needed real redesign: smtml has no `Expr.substitute`, so the old
   `f` (one pre-built term) + `Expr.substitute_one` pattern is replaced by re-encoding `e` from
   scratch on every call via a resolver that special-cases `x` (`mk_func_of_expr`) — this is the
   "resolver-based re-encoding" approach flagged as the design direction before this step started.
   `declare_f_inv`'s uninterpreted-function case no longer needs to declare a domain sort list up
   front (`Expr.app`/`fresh_symbol` infer domain from actual call-site arguments), which let
   `define_f_linear` drop the now-unused `params_bool_sorts` machinery entirely. The one new
   correctness-sensitive gap: `define_f_linear`'s "mod p" step needs genuine *Euclidean* mod
   (result always in `[0, n)`, matching `TIntegerBounded n`'s invariant) — the old code used Z3's
   `mk_mod` directly for this, but smtml exposes no `Binop` reaching it at all (same gap as step
   5's `Mod`, but here the *old* code's own semantics were already Euclidean, so `Ty.Binop.Rem`
   alone would be wrong, not just inconsistent — unlike step 5's `Mod`, which intentionally kept
   `Rem`'s truncating semantics to match `Ir.Expr`'s reference interpreter). Fixed by synthesizing
   Euclidean mod from `Rem` + one `ite` (`mk_euclid_mod`: truncating remainder is already in
   `(-n, n)`, so add `n` exactly when negative). `TPair` in `declare_f_inv`'s uninterpreted-function
   branch is now an explicit `failwith` rather than a partially-working sort lookup — checked this
   is behavior-preserving, not a regression: `mk_constraint_of_type` already unconditionally failed
   on any `TPair` in `x :: params` *before* `f_inv` would ever actually be applied, both before and
   after this port, so the crash just moves earlier in the same call chain for the same reason.
   Checkpoint reached: `dune build probi/lib/smtencoding` and `dune runtest probi/test/smtencoding`
   (the step-1 characterization tests) both pass — first real green checkpoint since starting the
   port. The characterization tests are a real, non-trivial confirmation here: `Mod` inside `e`
   itself (e.g. `multiparty-sum-bluebell-inside`'s `(x2 - r21 - r22) % 101`, where `x2` is
   unconstrained and can drive the dividend negative) goes through step 5's truncating `Rem`, not
   Euclidean — worked through the argument that this can't change the SAT/UNSAT verdict (truncating
   and Euclidean remainder are congruent mod `n` by construction, and `f_inv`'s own `mk_euclid_mod`
   normalizes either representative back into `[0, n)` correctly), and the actual test run confirms
   it empirically (all 5 pinned verdicts unchanged, including the 30s-timeout `ot-unif` case). Also
   updated `probi/test/smtencoding/test_utils.ml` (dropped the `Z3.mk_context`/`ctx` threading) and
   `probi/test/smtencoding/dune` (`z3` → dropped entirely, not needed directly by the test lib).
   **Stopping here per Flavio's instruction: wait for audit before starting step 7.**
7. **(DONE, commit pending) Port `precise_assertions`, group 1: `prob_space_t.ml` +
   `leaf_prob_space.ml` + `prob_space.ml`.** Done together with step 8 (both were needed before
   either would build or test, since `prob_space.ml` already calls into
   `Check_independency.are_indep_constraint`, a group-8 file). `prob_space_t.ml`'s `Z3.Expr.expr`
   fields become `Smtml.Expr.t` mechanically. `leaf_prob_space.ml`/`prob_space.ml` lean on step 4's
   `equal_encoded`/`expect_scalar` at every point that used to be a plain `Z3.Boolean.mk_eq`: a
   distribution's support value (`nth_support`) and the state expression it's compared against are
   both `encoded_value` now (a `TPair`-typed distribution's support values are genuinely `Pair`),
   so `make_state_in_atom_dist`/`has_model_constraint_dist` needed `equal_encoded` instead of a bare
   equality — this is exactly the case `equal_encoded` was designed for in step 4. `mu`/probability
   values stay always-scalar (real), so `prob_space_t.ml`'s own fields don't need to know about
   `encoded_value` at all. Swapped `z3` → `smtml` in `probi/lib/precise_assertions/dune`.
8. **(DONE, commit pending) Port `precise_assertions`, group 2: `search_frame.ml` +
   `pspace_ordering.ml` + `check_independency.ml`.** These are the files with real
   `Solver.push/pop/check/model` calls and the timeout/params-at-create pattern.
   `check_independency.ml`/`pspace_ordering.ml` port mechanically onto `Z3Batch`/`mk_and_all` (new
   in `smt_utils.ml`, alongside a symmetric `mk_or_all`). `search_frame.ml` needed real redesign in
   two places:
   - `get_random_value` (for `TPair` universal variables) used to call the now-deleted
     `encode_pair_value`; it's now a direct, recursive `encoded_value` builder
     (`Scalar`/`Pair`), and `randomize_universal_vars` asserts each variable's random value via
     `equal_encoded (mk_basic_const ...) (get_random_value ...)` instead of needing a separately
     threaded `Sort.sort`.
   - `le_random_universals` used one persistent `Z3.Solver.solver` with `Z3.Solver.set_parameters`
     called *twice* (a short timeout for the random-assignment probing loop, the full timeout for
     the real check) — smtml solvers have no post-creation way to change params at all. Split into
     two `Z3Batch.t` instances (a short-timeout "probe" solver for the retry loop, a fresh
     full-timeout solver for the real check, re-adding the constraints the probe solver had
     accumulated). Verified this is equivalent, not just plausible: `Solver.Batch` never commits
     assertions permanently into the underlying Z3 solver via `assert` — every `check` call just
     replays the batch's current in-memory assertion list to Z3 as that call's `assumptions` — so
     re-adding the same constraints to a new `Z3Batch.t` reproduces exactly what reusing one Z3
     solver's persistent assertion stack did.
   - Model inspection: `Z3.Model.eval`/`get_const_interp` become `Smtml.Model.evaluate` (symbol-only
     lookup) in `search_frame.ml`'s `extract_indicators` (which already introduces fresh indicator
     *symbols*), but the *test* helper `get_inclusion_map.ml` evaluates raw indicator *formulas*
     directly (no symbol involved) — smtml's `Model.t` has no Z3-`Model.eval`-style "evaluate an
     arbitrary expression" primitive, only symbol lookup. Used `Solver`'s `get_value : t -> Expr.t
     -> Expr.t` instead (evaluates an arbitrary expression against the solver's last model),
     available on every solver mode including `Batch`.

   **Found and fixed a real, pre-existing bug in step 5's `encode_expr.ml`** while getting these
   tests to pass (not something this step's own code introduced): the general `Binop` case
   dispatched on `Smtml.Expr.ty e1` to decide which SMT operator family to use (arithmetic vs.
   boolean). This is wrong whenever `e1` is itself the result of a nested comparison — for a
   `Relop` node, `Expr.ty` returns the *operand* type (eg. `Ty_real` for comparing two reals), not
   `Ty_bool` — confirmed by reading `expr.ml`'s `ty` function directly. So an expression like `(p
   >= 0) && (p <= 1)` (exactly the kind of pure fact these tests exercise) hit the catch-all
   `Invalid_argument "Invalid type of operands"` instead of the `And`/`Ty_bool` case. Fixed by
   dispatching on the IR's own static type (`a1.tau`) instead of re-deriving a type from the
   already-built SMT term — added `Encode_program_states.smt_ty_of_basic : basic_var_type ->
   Smtml.Ty.t` as the reliable source of truth, used in `encode_expr.ml` and available for any
   future call site with the same shape of question. This bug was invisible to steps 5-6 because
   none of the `is_invertible` characterization tests combine two comparisons under a boolean
   connective; it surfaced immediately once `precise_assertions`' pure-fact conjunctions
   (`p >= 0.0 && p <= 1.0`, the standard "p is a probability" side-condition threaded through
   several `test_utils.ml` helpers) were exercised for the first time under smtml.

   Checkpoint reached: `dune build probi/lib/precise_assertions` and
   `dune runtest probi/test/precise_assertions` both pass — including `test_make_pspace.ml`, whose
   `%expect` blocks pinned Z3's own expression-printer output (`(/ 1.0 2.0)`, `(+ 1.0 (* (- 1.0)
   p))`, ...); smtml's printer uses a different, prefix-operator format (`0.5`, `(real.sub 1. p)`,
   ...) with slightly weaker constant folding in one spot (a benign `* 1.` left over from an
   `IndepProd` factor that used to cancel under Z3's simplifier). Checked every promoted value is
   numerically identical to the pre-migration output before running `dune promote` — this is
   exactly the kind of implementation-detail-only diff `dune promote` exists for, not a semantic
   regression. Also dropped the now-unnecessary `solver` library dependency from
   `probi/test/precise_assertions/dune` (nothing in that test suite actually references it; it was
   only ever needed transitively, and step 9 isn't done yet so it wouldn't have built).
   **Stopping here per Flavio's instruction: wait for a checkpoint audit before starting step 9.**
9. **(DONE, commit pending) Port `solver/*` glue: `solve_goal_precise.ml`, `solver_search.ml`,
   `solver_interface.ml`, `solve_steps.ml`, `match_distributions.ml`.** Done directly rather than
   delegated, mostly mechanical as expected once 4-8 existed as a reference: `Z3.context` is
   dropped everywhere (no smtml equivalent needed, per the architecture notes), and
   `Z3.Solver.solver` becomes `Smtencoding.Smt_utils.Z3Batch.t` at the two call sites that
   actually touch the solver (`solve_goal_precise.ml`, threaded down through `solver_search.ml`/
   `solver_interface.ml`). `solve_goal_precise.ml`'s `push`/`pop`/`check`/status-match got a real
   port: `Z3.Solver.push/pop solver` → `Z3Batch.push/pop solver`, and the three-way
   `UNSATISFIABLE`/`UNKNOWN`/`SATISFIABLE` match becomes smtml's polymorphic-variant
   `` `Unsat``/`` `Unknown``/`` `Sat`` (returned directly by `Pspace_ordering.le`, which already
   does its own `add`+`check` internally per step 8 — `solve_entailment_precise` just wraps that
   one call in `push`/`pop` as before, so a failed/succeeded check doesn't leak its extra
   assertion into the caller's solver state). `match_distributions.ml`/`solve_steps.ml` needed
   only the `ctx` parameter dropped from `find_matching_distr`/`match_unif_transform`/
   `match_unif_transform_check_f_inv`/`make_step_q`/`make_step_q_inner`/`make_all_steps_q_inner`
   and their call sites, since `Smtencoding.Invert_functions.is_invertible` (step 6) already
   dropped its own `ctx` parameter. No `dune` file changes were needed: `probi/lib/solver/dune`
   never listed `z3` directly (it relied on transitive access to `Z3.context` via
   `implicit_transitive_deps`, dune's default), and the same is true of its transitive access to
   `Smtencoding`/`Smtml` now.
   Checkpoint reached: `dune build probi/lib/solver` passes; whole-project `dune build` now fails
   only in `probi/bin/*` (step 10, unstarted) — every library-level checkpoint through
   `precise_assertions` → `solver` is now green. `dune runtest probi/test/solver
   probi/test/smtencoding probi/test/precise_assertions` all pass (`probi/test/solver` itself
   never had any Z3/smtml dependency to begin with — confirmed via grep before starting — so it
   needed no changes at all).
   **Stopping here per Flavio's instruction: wait for a checkpoint audit before starting step 10.**
10. **(DONE, commit pending) Port `bin/*`: `main.ml`, `solve_precise.ml`, `test.ml`.** Solver/params
    construction; `Z3.set_global_param "parallel.enable"/"parallel.threads.max"` → smtml has no
    global-param setter, so passed through the single `create` call instead, via
    `Smtml.Params.(default () $ (Timeout, ...) $ (Parallel, true) $ (Num_threads, 4))` — same
    effective scope as before, since `main.ml` only ever creates one solver anyway.
    `solve_precise.ml`/`test.ml`'s debug dump of `Z3.Solver.to_string solver`/
    `Z3.Solver.string_of_status` has no direct smtml equivalent (`Z3Batch.get_assertions` exists
    but is `[@deprecated]`, and dev-profile treats that as a build error); replaced with a
    plain match on smtml's `` `Sat``/`` `Unsat``/`` `Unknown`` printed as
    "satisfiable"/"unsatisfiable"/"unknown", dropping the raw-assertion-dump line (cosmetic
    debug-only output, not behavior). Swapped `z3` → `smtml` (+ `smtencoding`, for the direct
    `Smtml.Params`/`Smtencoding.Smt_utils.Z3Batch` references) in all three `probi/bin/dune`
    stanzas. Checkpoint reached: **whole-project `dune build` is green for the first time since
    step 3.** Smoke-tested all three binaries against `test-inputs/otp-unary` — `main` prints
    "Solved", `solve_precise`/`test` both print "unsatisfiable" (the entailment negation being
    checked), matching pre-migration behavior. `grep -rn 'Z3\.' probi/` now only matches
    explanatory comments and `probi/spike_smtml/` (scheduled for removal in step 12) — no real
    code references `Z3.*` anywhere.
11. **(DONE, commit pending) Full regression pass.** `dune runtest` (all) passes clean.
    `probi/test/test-all-inputs.sh &> probi/test/test-all-inputs-output.txt` diffed against the
    pre-migration baseline surfaced two genuine `Solved` → `Unsolvable` verdict regressions
    (`ot-indep-inspired`, `ot-unif`), both traced to the same root cause and fixed/documented —
    see the writeup below. The pre-existing, migration-unrelated `multiparty-sum-bluebell-wrong`
    case is kept; the pre-existing `--invert-functions-timeout=2000` flag in
    `test-all-inputs.sh` was tried reverted (bare default 1000ms) but made things worse, so was
    put back at its original 2000ms (needed, not sufficient — see `ot-unif` below).

    **Root cause (two real bugs, found by investigating the `ot-indep-inspired` regression):**
    1. Step 5 made `Encode_expr`'s `Mod` case use smtml's truncating `Rem` (matching, at the
       time, `Ir.Expr`'s own truncating-`%` reference interpreter), while `invert_functions.ml`'s
       `f_inv` wraparound correction (`define_f_linear`'s `mk_euclid_mod`, needed because
       `TIntegerBounded n`'s domain is `[0,n)` by definition) stayed Euclidean. Before the
       migration both were Euclidean (Z3's native `mk_mod`), so `f_x`'s re-encoding of the
       source expression and `f_inv`'s correction were self-consistent; post-step-5 they
       diverged, breaking the invertibility round-trip identity whenever an unbounded parameter
       *inside* the modulus goes negative (exactly `ot-indep-inspired`'s `f0 = (m0 + ...) % 32`
       shape, where `m0`'s *declared* type is unbounded `Int` even though its actual
       distribution never goes negative — the check is conservative over the declared type).
       **Fixed at the root**, not by special-casing `invert_functions.ml`: made `Ir.Expr`'s own
       `eval_binop`'s `Mod` case use `Base.Int.( % )` (Base's Euclidean mod, always in `[0,n)`
       for positive `n` — confirmed via `int_intf.ml`'s own doc comment) instead of `Int.rem`,
       and made `Encode_expr`'s `Mod` match it (`Smt_utils.mk_euclid_mod`, synthesized as
       `ite(Rem e n < 0, Rem e n + n, Rem e n)` since smtml has no `Ty.Binop` reaching Z3's
       native `mk_mod` — confirmed by reading `z3_mappings.ml`: the native `mod_` function
       exists in the Z3 backend but is never dispatched from `Ty.Binop.t`). This makes `%`'s
       semantics consistent everywhere, a strictly better fix than threading a special flag
       through just for `invert_functions.ml`.
    2. A second, independent `Expr.ty`-misreporting bug, same family as step 7/8's `Relop` find
       but on `Bool.ite`: `Expr.Bool.ite c r1 r2` stores `Ty_bool` (the *condition*'s type) as
       its node's `ty` field, not the branch/value type. `define_f_linear` used
       `Smtml.Ty.equal (Smtml.Expr.ty e) Smtml.Ty.Ty_bool` to sort actual params into
       boolean/integer buckets — silently wrong whenever a param's actual value is itself a
       compound `ite`-based Int term, which is exactly what happens once `f_x`/`f_inv` compose
       during the round-trip check (now that `Mod` synthesizes an `ite` from fix 1 above; masked
       before that fix, since `f_x`'s truncating `Rem` was a plain `Binop`, correctly typed).
       **Fixed** by partitioning on the parameters' static IR types (already known, positionally
       parallel to the actual-params list) instead of re-deriving type from the built SMT term —
       same "trust the IR's own type, not smtml's per-node `ty` cache" principle as the step 7/8
       fix.

    **Residual regression, accepted and documented (not further fixed here):** with both bugs
    fixed, the invertibility formula is provably correct (hand-verified witness), but Z3 itself
    can no longer decide it within a practical budget once the round-trip composes two
    `mk_euclid_mod`-synthesized (`ite`+`Rem`) expressions — confirmed `` `Unknown`` (not
    `` `Unsat``, so not a false rejection of the math) even at 120s, vs. instant `Sat` under the
    old native `mk_mod`. This is a genuine smtml capability gap (native Euclidean mod exists per
    backend but isn't exposed through the portable `Ty.Binop` surface), not something fixable by
    more OCaml-side cleverness without either reaching into backend-specific internals (fragile,
    breaks portability) or a smarter encoding of the round-trip check (not attempted). Discussed
    with Flavio; decision was to accept and document rather than chase further:
    - `ot-indep-inspired`: genuinely intractable for Z3 at this shape (confirmed hung the real
      solver, not just the isolated unit test, for 280s+ before being killed). Flipped from
      `[x]` to `[ ]` in `TODO.md` with the full writeup, and the isolated repro is pinned as its
      own characterization test (`test_invert_functions.ml`'s "otp-unary-scale-up" case, now
      `TIntegerBounded 32` for the solved-for variable — matching the real call site in
      `match_unif_transform` — asserting `false`, since even 120s doesn't resolve it). That test
      also incidentally fixed a second, unrelated problem: as originally written by Flavio it
      used *unbounded* `TInteger` for the solved-for variable on *both* sides, which asks a
      mathematically unsatisfiable question regardless of backend (`(k+m)%32` isn't injective
      over unbounded `k`) — corrected to match the real call site's type.
    - `ot-unif`: same root cause, but here it's merely *slow*, not intractable — confirmed
      `Solved` again at a 30s timeout (~35s wall time), matching what
      `test_invert_functions.ml`'s own "ot-unif" case already pinned pre-migration (that test's
      comment already documented a similar 1s-default false-negative under the old Z3 code, so
      this shape was already timing-marginal before smtml). Left `[x]` in `TODO.md` with a note:
      the verdict is still correct given enough budget, so this is a timing regression, not a
      proof regression — matches Flavio's own expectation stated before starting this step
      ("I expect step 11 may have some regression in terms of execution times, but not actual
      results"). Not baked into `test-all-inputs.sh`'s shared timeout: tried bumping it to 40s
      to cover this, but that made *every* genuinely-unsolvable input (eg. `ot-indep`,
      `multiparty-sum-psl`) also burn the full 40s before correctly concluding `Unsolvable`,
      ballooning the suite's total runtime far more than one input's timing regression is worth.

    Regenerated `test-all-inputs-output.txt` after the fixes; the only remaining diff against the
    pre-migration baseline is exactly these two documented, understood verdict changes (plus
    normal timing noise on every other line, and the pre-existing `multiparty-sum-bluebell-wrong`
    addition) — confirmed via `diff` with `Time taken` lines stripped.
12. **Cleanup. (DONE, commit pending)** Removed `probi/spike_smtml/` (`git rm -r`) — its exploratory
    spikes (fresh uninterpreted symbols, forall/exists, `App`, solver + model read) were only ever
    meant to de-risk the real `invert_functions.ml` port before committing to it, and every finding
    they produced is already folded into the real code.

    Confirmed no live `Z3.*` references remain: `grep -rn 'Z3\.' probi/` (after the removal) matches
    only three explanatory comments (`invert_functions.ml`, `encode_program_states.mli`,
    `search_frame.ml`) contrasting old Z3-API behavior with the new smtml code next to it — no
    `open Z3` or executable `Z3.*` calls anywhere.

    Checked whether the `z3` `depends` entry in `dune-project`/`probi.opam` could be dropped:
    `opam show smtml -f depopts` lists `z3` only as a *depopt* (one of several interchangeable
    backends — `alt-ergo-lib`, `bitwuzla-cxx`, `colibri2`, `cvc5`, `z3`), not a hard dependency, and
    smtml's own `libraries` stanza is just `smtml` (no separate `smtml.z3` findlib sub-library) —
    `Z3_mappings` is a module inside the main `smtml` library, built from `z3_mappings.default.ml`
    only when smtml's own build detects the `z3` opam package installed (otherwise a `nop` stub with
    `assert false` bodies is used instead, e.g. `mod_` in `bitwuzla_mappings.default.ml`). Since
    `Smt_utils.Z3Batch = Solver.Batch (Z3_mappings)` is used unconditionally throughout probi, a
    fresh `opam install .` without `z3` in `probi.opam`'s `depends` could in principle resolve a
    smtml build with only the `nop` backend selected, compiling fine (same module signature) but
    failing every solver call at runtime. Kept the `z3` dependency in both `dune-project` and
    `probi.opam` — it's still load-bearing, just indirectly (pins which backend smtml itself picks),
    not because probi's own code calls into the `z3` findlib package directly.

    Checked `CLAUDE.md`/`TODO.md`/`README.md` for a stale "migration underway" framing or the old
    z3-4.16/GCC-13 build note: neither ever leaked into those files (`CLAUDE.md`'s Z3 mentions are
    just the accurate architecture description — Z3 is still the actual backend in use, only reached
    through smtml now; `README.md`'s "packages needed by z3" setup note is still accurate for the
    same reason) — nothing to change there. The GCC-13 build note lives only in this plan document's
    own step 3, which is a dated log entry and correctly stays as history.

    Final verification: `dune build` and `dune runtest --force` both clean.

## Testing strategy

Prefer catching regressions at the smallest scope that's actually checkable given the
library-boundary constraint above: single-library `dune build`/`dune runtest` the moment a
library closes out (steps 6, 8, 9), full `dune build`/`dune runtest` at step 10, full
`test-all-inputs.sh` diff at step 11. Don't defer all testing to the end — the point of
grouping steps by dependency layer is that steps 6 and 8 already give real pass/fail signal
before the whole tree builds.
