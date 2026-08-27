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
- **No product/datatype sort.** Z3's `Datatype.mk_sort`/`get_constructors`/`get_accessors` (used
  in `encode_program_states.ml`'s pair encoding, and consumed by `encode_expr.ml`'s
  `First`/`Second` unop and `encode_comma`) has no smtml equivalent that the docs surface
  (`Ty.t` has no tuple/record/ADT constructor; `Ty_list`/`Value.List` exist but are the
  SMT-LIB `List` theory, not a general typed-pair mechanism — unconfirmed either way without
  hands-on testing). **This is the single biggest open design question in the port.** Needs a
  short spike (step 3 below) before `encode_program_states.ml` can be ported for real, since
  the fix will likely change `encode_typed_expr`'s return shape (currently
  `Expr.expr * Sort.sort`, single opaque SMT value) for every caller. Most likely shape:
  represent a probi pair as an OCaml-level pair of two independent `Smtml.Expr.t` values
  (never fused into one SMT term), with `First`/`Second` becoming pure OCaml projections and
  pair equality/ITE distributing over both components at encode time. Confirm this actually
  works for the one thing that needs a *single* SMT value spanning a pair — grep first;
  `search_frame.ml`'s `random_value_of_type` and `mk_basic_sort` callers may or may not
  actually need `TPair` at all (check before assuming the general case must be handled).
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

3. **Spike: pair encoding + gensym helper.** Resolve the open design question above by writing
   throwaway code in `probi/spike_smtml/` (extend `spike.ml` or add a second spike file)
   against the real installed `smtml`. Output of this step is a short decision recorded at the
   top of `encode_program_states.ml` (or in this plan file, updated) plus the gensym helper's
   signature. Not a subagent task — needs interactive judgment on a genuinely open question.
4. **Port `smt_utils.ml` + `encode_program_states.ml`(.mli).** Foundational encoding
   primitives: sorts, numerals, the pair encoding decided in step 3, the simplify helpers.
   Swap `z3` → `smtml` in `probi/lib/smtencoding/dune`. Checkpoint:
   `dune build probi/lib/smtencoding` will still fail (downstream files in the same library
   aren't ported yet) — that's expected per the granularity note above; there's no finer
   checkpoint available here than getting the two files themselves to typecheck by eye.
   Good subagent task once step 3's decision is written down.
5. **Port `encode_distributions.ml` + `encode_expr.ml`.** Depends on step 4's primitives.
   Checkpoint: still same library, still not buildable alone (quantifiers_utils/invert_functions
   remain). Good subagent task.
6. **Port `quantifiers_utils.ml` + `invert_functions.ml`.** Depends on steps 4-5. This is the
   file the step-1 characterization tests exist to guard. Checkpoint:
   `dune build probi/lib/smtencoding` and `dune runtest probi/lib/smtencoding` should now both
   pass (this closes out the library) — first real green checkpoint since starting the port.
   Good subagent task, but its own verification step (running the characterization tests) is
   load-bearing, so review its diff against `is_invertible`'s Z3 semantics carefully rather
   than trusting a clean test run alone (the tests only cover 5 expression shapes).
   After this step, stop and wait for audit from Flavio. This is the most crucial checkpoint in the entire refactor.
7. **Port `precise_assertions`, group 1: `prob_space_t.ml` + `leaf_prob_space.ml` +
   `prob_space.ml`.** Pure encoding, no solver calls. Swap `z3` → `smtml` in
   `probi/lib/precise_assertions/dune`.
8. **Port `precise_assertions`, group 2: `search_frame.ml` + `pspace_ordering.ml` +
   `check_independency.ml`.** These are the files with real `Solver.push/pop/check/model`
   calls and the timeout/params-at-create pattern. Checkpoint:
   `dune build probi/lib/precise_assertions` should pass.
   Update also the test helpers (`probi/test/precise_assertions/test_utils.ml`,
   `get_inclusion_map.ml`, `test_pspace_le.ml`, `test_make_pspace.ml`) and make sure `dune runtest probi/lib/precise_assertions` also pass.
9. **Port `solver/*` glue: `solve_goal_precise.ml`, `solver_search.ml`, `solver_interface.ml`,
   `solve_steps.ml`, `match_distributions.ml`.** Mostly type-signature updates
   (`Z3.context`/`Z3.Solver.solver` → whatever step 3-8 settled on, likely nothing + a
   `Smtml.Solver...t`); `solve_goal_precise.ml` also needs its `push`/`pop`/`check`/pattern-match
   on status ported for real. Good subagent task — mechanical once 4-8 exist as a reference.
10. **Port `bin/*`: `main.ml`, `solve_precise.ml`, `test.ml`.** Solver/params construction,
    the `parallel.enable`/`threads.max`/timeout global-param question from the architecture
    notes above. Swap `z3` → `smtml` in all three `probi/bin/dune` stanzas. Checkpoint:
    **`dune build` (whole project) should go green here for the first time since step 3.**
11. **Full regression pass.** `dune runtest` (all), then
    `probi/test/test-all-inputs.sh &> probi/test/test-all-inputs-output.txt` and
    `git diff probi/test/test-all-inputs-output.txt` against the pre-migration baseline —
    note there are already-uncommitted, migration-unrelated changes to that file and to
    `test-all-inputs.sh` in the working tree (new `multiparty-sum-bluebell-wrong` case, timing
    noise). Keep the new `multiparty-sum-bluebell-wrong`, try reverting the change to the timing noise but keep it if it's needed to make the tests pass.
    Investigate and fix any `Solved`/`Unsolvable`
    verdict changes (timing-only diffs are expected and fine, per the simplify-tactics note
    above). Not a subagent task — verdict regressions need the same judgment as step 3.
12. **Cleanup.** Remove `probi/spike_smtml/` (no longer needed once the real port is done and
    reviewed).
    Confirm no `open Z3`/`Z3.` references remain (`grep -rn 'Z3\.' probi/`), drop the `z3`
    `depends` entry from `dune-project`/`probi.opam` if nothing needs it directly any more
    (smtml likely still pulls it in transitively as its default backend — check
    `opam list` before assuming it can go). Update `TODO.md`/`CLAUDE.md` to drop the
    now-resolved z3-4.16/GCC-13 build note and the "migration underway" framing.

## Testing strategy

Prefer catching regressions at the smallest scope that's actually checkable given the
library-boundary constraint above: single-library `dune build`/`dune runtest` the moment a
library closes out (steps 6, 8, 9), full `dune build`/`dune runtest` at step 10, full
`test-all-inputs.sh` diff at step 11. Don't defer all testing to the end — the point of
grouping steps by dependency layer is that steps 6 and 8 already give real pass/fail signal
before the whole tree builds.
