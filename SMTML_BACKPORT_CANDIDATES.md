# Backport candidates from `smtml` branch

Context: the `smtml` branch (full diff: `git diff main..smtml`) migrated the SMT backend from
the `z3` OCaml bindings to `smtml`, but introduced a critical regression in
`Invert_functions.is_invertible` (see `TODO.md`'s `ot-indep-inspired`/`ot-unif` entries on that
branch, and `SMTML_MIGRATION_PLAN.md`) — smtml has no `Ty.Binop` reaching Z3's native `mk_mod`, so
`Euclidean mod is synthesized via `ite`, and composing two synthesized instances is too hard for
Z3's heuristics to decide in practical time. Branch will not be merged for now.

This file lists what from that branch's 17 commits is *not* smtml-dependent and could be
backported to `main` independently. Assembled by diffing every file between the branches and
classifying each hunk as either mechanical smtml-API translation (not portable — the whole point
was to change the API) or a genuine, library-independent change. When in doubt, a change is
included below rather than dropped, per instructions — this list is meant to be trimmed at review
time, not to be exhaustive-but-safe on its own.

## Status: backported to main (2026-08-31)

Everything under "High priority", "Good to backport", "Worth backporting", "Documentation fixes",
and "Maybe" below has been ported to `main` as six commits (dependency/tooling bumps landed first,
since they fixed a broken pre-commit hook that would otherwise have blocked the rest):

- `5b74d14` — menhir constraint bump, devcontainer `debian-13` image, `.ocamlformat` 0.29.0 (the
  "Maybe" section's three items, all included after verification: main's `Dockerfile` was already
  on `debian-13` so the devcontainer bump fixes a pre-existing drift, and main's installed
  `ocamlformat` was already 0.29.0 so `dune fmt`/the pre-commit hook was silently broken before
  this).
- `dbb27ce` — cherry-picked `f8b8e78` (characterization tests for `is_invertible`) verbatim.
- `244c718` — the `Ir.Expr.eval_binop` `Mod` fix ("High priority" above). Regenerated
  `test-all-inputs-output.txt`; every verdict unchanged, reviewed directly.
- `f329869` — the `get_inclusion_map.ml` `get_containing_atom` hardening.
- `ae49540` — the CLAUDE.md/`.gitignore` doc fixes, with Flavio's amendment applied ("no stable
  name yet" line kept, not removed).

The "Not needed" and "Not backportable" sections below were correctly left alone: the
`ocaml-compiler` lock-dir workaround doesn't exist on `main` to remove, and everything in "Not
backportable" is genuinely smtml-specific.

## High priority — real bug fix

- **[probi/lib/ir/expr.ml](probi/lib/ir/expr.ml) — `eval_binop`'s `Mod` case: `Int.rem` →
  `Int.( % )`.**
  Found while migrating (commit `770342e`, "Step 11"). `Ir.Expr`'s own evaluator for `%` was
  truncating (`Int.rem`, can go negative), but `main`'s Z3 encoding of `Mod` already uses
  `Z3.Arithmetic.Integer.mk_mod`, which is Z3's *Euclidean* mod (always in `[0, n)` for positive
  `n`). **This means `main` already has two inconsistent definitions of `%`** — the plain OCaml
  interpreter (`Ir.Expr.eval_binop`) and the SMT encoding (`Encode_expr`) disagree today whenever
  the dividend can be negative. The fix (switch the evaluator to `Base.Int.( % )`) is a one-line,
  self-contained correctness fix that doesn't touch `Encode_expr` at all, since Z3's `mk_mod` is
  already Euclidean — no synthesized `ite`-based mod needed on `main`, unlike on the smtml branch.
  Confirm test-inputs are unaffected (or improve) with `dune runtest` + the full-suite script
  before merging.

## Good to backport — new tests, no smtml dependency

- **Characterization tests for `is_invertible`** — commit `f8b8e78` ("Add characterization tests
  for is_invertible"), the very last commit before the migration starts (`0e7481a` adds the plan
  right after it). Entirely `Z3`-based (`probi/test/smtencoding/dune`,
  `test_invert_functions.ml`, `test_utils.ml`), predates any smtml code, and can likely be
  cherry-picked as-is:
  `git cherry-pick f8b8e78`
  Pins current Z3-backed invertibility verdicts for otp-unary, multiparty-sum-bluebell-inside,
  poly-hash-unif/-indep, ot-unif shapes. Worth doing regardless of anything else in this list —
  it's regression protection for exactly the function that later regressed.

## Worth backporting — small robustness fix in test helper

- **[probi/test/precise_assertions/get_inclusion_map.ml](probi/test/precise_assertions/get_inclusion_map.ml)**
  (from commit `19c6b76`, "Minor cleanups"): `get_containing_atom` used to silently take
  `List.hd indicators_true`, ignoring the possibility of more than one containing atom. The branch
  changes it to pattern-match explicitly and `failwith` if more than one indicator is true —
  a genuine test-helper correctness/debuggability improvement, unrelated to the SMT backend
  choice (only the *type* of the SMT expressions inside the same file changed for smtml reasons;
  this particular hunk is pure list-handling logic).

## Documentation fixes (stale on `main` today, independent of smtml)

- **[CLAUDE.md](CLAUDE.md)**:
  - Remove "The project has no stable name yet." (stale — the project is `probi`).
     [Flavio amendment: the name `probi` is still tentative, leave this bit]
  - Add "Always add your authorship to commits explicitly." to the Commands section.
  - Replace the "Environment setup" section: `main`'s CLAUDE.md currently claims the project
    "uses dune's built-in package management, not a separate opam switch per se," but
    `dune-workspace` **on `main` already** declares `(context (opam (switch default)))` — the
    docs and the actual config already disagree today. The smtml branch's rewritten section
    (explaining that `dune build`/`dune runtest` hit a real opam switch, that `dune.lock/` is
    dormant, and that new deps need `opam install` against `probi.opam`) is accurate for `main`
    as-is and should be backported regardless of smtml.

- **[.gitignore](.gitignore)**: add a `.claude` entry. Unrelated to smtml, generally useful hygiene.

## Not needed — `dune-workspace`'s `ocaml-compiler` constraint no longer reproduces

The `smtml` branch's `dune-workspace` added a `(lock_dir (constraints (ocaml-compiler (< 5.4.2))))`
to work around a `dune pkg lock` failure: `ocaml-compiler.5.5.0`'s install script uses a
`%{build-id}%` substitution that (per the commit's comment) dune's opam-file translator rejected
outright. Tested this directly in the current devcontainer (dune 3.23.1): temporarily removed the
constraint and ran `dune pkg lock` — it completed cleanly and selected `ocaml-compiler.5.5.0` for
`x86_64/linux` with no error. So the failure doesn't reproduce on this container's current
toolchain (dune was already 3.23.1 when the workaround was written 4 days ago, so this is more
likely `opam update` having since pulled a revised `ocaml-compiler.5.5.0` opam file from
opam-repository than a dune version bump — root cause not fully pinned down). Either way: **removed
the now-unnecessary constraint from `dune-workspace` on this branch** (not backported to `main` —
`main` doesn't have this file's `lock_dir` block to begin with, so there's nothing to remove there;
just noting it here so a from-scratch backport doesn't reintroduce it). `dune.lock/` itself was left
untouched (still gitignored/dormant either way).

If this surfaces again on a fresh container (e.g. a different opam-repository snapshot), the fix is
either re-add this constraint, or `opam install dune.3.24.2` (latest available in this repo's index
as of 2026-08-31; dry-run confirmed no conflicts, just a recompile of every dune-linked package).

## Maybe — infra changes that were *triggered* by the smtml migration but may stand alone

These were made to unblock building `smtml`/`z3 4.16`, but might be independently reasonable;
flagging for a judgment call rather than dropping outright, since the instructions favor
over-including here:

- **[probi.opam](probi.opam)**: bump `menhir` constraint to `{>= "20180523"}`. Trivial, likely
  harmless, but wasn't obviously required by anything on `main` — verify before backporting.
- **[.devcontainer/devcontainer.json](.devcontainer/devcontainer.json)**: base image
  `jammy` → `debian-13`. This was specifically needed to get a modern-enough toolchain for
  `z3 4.16`/`smtml` (see `SMTML_MIGRATION_PLAN.md` step 2). Not obviously needed on `main`, which
  only requires `z3 >= 4.15`; recommend leaving this alone unless there's an independent reason to
  bump the devcontainer.
- **[probi/.ocamlformat](probi/.ocamlformat)**: version bump `0.28.1` → `0.29.0`. Formatter-only;
  backporting it alone is fine but will likely produce an unrelated repo-wide reformatting diff
  the first time `dune fmt` runs — do this as its own isolated commit if pursued, not bundled with
  anything else.

## Not backportable — everything else

Every other file in the diff (`probi/bin/*`, `probi/lib/smtencoding/*`,
`probi/lib/precise_assertions/*`, `probi/lib/solver/*`, the rest of the `probi/test/*` %expect
files, `dune-project`, `probi.opam`'s `z3`/`smtml` deps, `SMTML_MIGRATION_PLAN.md`) is either:
- mechanical smtml-API translation (dropping `Z3.context` parameters, `Z3.Expr.expr` →
  `Smtml.Expr.t`, `Z3.Solver.status` → `` [`Sat | `Unsat | `Unknown] ``, etc.) that only makes
  sense if `smtml` is actually adopted, or
- a bug that was introduced *by* the migration and fixed within the same migration (e.g. the
  `Bool.ite`/`Relop` type-misreporting bugs in `invert_functions.ml`/`encode_expr.ml`, both
  artifacts of `Smtml.Expr.ty` reporting a compound node's operand/condition type instead of its
  value type — this class of bug does not exist against the real `Z3.Sort.get_sort_kind` API used
  on `main` today), or
- test `%expect` output that only matches smtml's expression printer, not Z3's.

None of these are candidates for backporting.
