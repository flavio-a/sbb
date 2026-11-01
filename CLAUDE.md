# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

`probi` is an OCaml research prototype for **automated entailment checking of probabilistic
separation-logic assertions**. It parses a program-independent input file describing a goal
`P ⊢ Q`, then tries to
prove it via a sequence of sound rewriting steps plus a fallback to Z3 for "precise" goals.

The project has no stable name yet.

## Commands

All commands run from the repository root (not inside `probi/`).

```sh
dune build              # build everything
dune build -w           # watch mode
dune exec main -- <path/to/test-input>          # run the solver on one input
dune exec main -- --print-steps=false <path>     # suppress step-by-step logging
dune exec main -- --help                         # see all CLI flags (timeouts, instantiation-max-size, etc.)
dune runtest             # run all inline (ppx_expect) tests
dune runtest probi/test/ir  # run tests in one directory
dune promote             # accept new .expected output for ppx_expect tests after intentional changes
```

Run the solver against every file in `test-inputs/` and capture output (diff against git to see
regressions/improvements):

```sh
probi/test/test-all-inputs.sh &> probi/test/test-all-inputs-output.txt
git diff probi/test/test-all-inputs-output.txt
```

One-shot check for result changes (timing changes ignored) on any file in `test-inputs/`:

```sh
probi/test/check-no-regression.sh
```

Benchmark the corpus (per-input solver/wall time as CSV; see `scripts/README.md`):

```sh
scripts/benchmark.py -o bench.csv
```

Formatting is enforced by `dune fmt` and
run automatically by the local pre-commit hook.
There is no separate lint step; `dune build` surfaces type errors and `.mli` mismatches.

Always add your authorship to commits explicitly.

### Environment setup

In the devcontainer, `dune build`/`dune runtest` actually run against a real opam switch —
`dune-workspace` declares `(context (opam (switch default)))` — not dune's built-in package
manager. A `dune.lock/` directory exists and is `.gitignore`d, but as of this writing it is
dormant: nothing points `dune build` at it. Don't assume editing `dune-project`'s `depends` and
running `dune pkg lock` is enough to change what `dune build` actually sees — install/upgrade the
package in the opam switch itself (e.g. `opam install . --deps-only`, or `opam install <pkg>`
directly), against the `probi.opam` file that `generate_opam_files true` keeps in sync with
`dune-project`.

## Architecture

The pipeline, front to back:

```
test-inputs/<name>  --(my_parser)-->  AST (ast/)  --(ir_of_ast)-->  IR (ir/)  --(solver)-->  proof / failure
                                                                        |
                                                                        v
                                                          precise_assertions + smtencoding (Z3)
```

Libraries under `probi/lib/`, in dependency order:

- **`ast`** — surface syntax types (`syntax.ml`/`.mli`), produced directly by the parser.
  Untyped/unannotated; close to the textual input format.
- **`ir`** — the internal representation used by the solver. Key modules:
  - `types.ml` — `basic_var_type`/`var_type`, `var_qualifier` (`VarProgram`, `VarUniversal`,
    `VarExistential`, `VarConditioning`), `annotated_identifier` (id + world index +
    type+qualifier).
  - `expr.ml` / `distribution.ml` / `assertions.ml` — typed expressions, distributions
    (`BernoulliF/I`, `Uniform`, `DeltaV`, `IndepProd`, `Marginal`, ...), and the assertion tree
    (`Pure`, `Sure`, `Dist`, `Relational`, `And`, `Star`, `Exist`, `Conditioning`). Each has
    substitution/renaming/free-variable helpers — most solver logic is expressed in terms of
    these (`subst_var`, `replace_var`, `fv`, etc.), not by hand-rolled recursion at call sites.
    The expression types live in `expr_types.ml`; `expr_gen.ml` holds the traversals generic
    in the distribution slot and re-exports the types, `expr.ml` instantiates them.
  - `expr_simplifications/` — domain-specific expression rewrites (e.g. `mod_arith.ml`:
    `((e % p) + e') % p` -> `(e + e') % p`), one file per rewrite with its own traversal,
    composed in `Expr_gen.domain_simplifications` and run by `simplify_expr` after its core
    pass. Add new syntactic rewrites here rather than inside the core simplifier.
  - `program_states.ml` — concrete `value` type (booleans/integers/reals/pairs) used once
    variables are resolved to constants.
  - `transformations.ml` + `transformations_utils/` — assertion-level rewrites shared by the
    solver (e.g. `merge_and_dist`, `sure_no_and`, existential lifting).
- **`ir_of_ast`** — elaborates parsed AST into typed IR (typechecking + annotation happens here).
- **`my_parser`** — menhir/ocamllex parser (`lexer.mll`, `basic_parser.mly`/`file_parser.mly`) for
  the `.probi`-style input file format (see below), plus `parser_utils.ml` as the entry point
  (`parse_file`) that produces a `parsed_file_ir` (AST parsed then lowered via `ir_of_ast`).
- **`precise_assertions`** — a *precise assertion* is a normal form (`conds`, sorted list of
  conditionings, plus a flat `*`-conjunction of leaves: `PrecisePure`/`PreciseSure`/`PreciseDist`)
  for which probability can be computed exactly. `make_precise_assertion.ml` converts an IR
  assertion into this form when possible; `prob_space.ml`/`leaf_prob_space.ml` model the
  induced probability space; `search_frame.ml` does syntactic frame inference (finding the
  "leftover" part of `P` not needed to prove `Q`); `check_independency.ml` / `pspace_ordering.ml`
  support entailment checks between precise assertions.
- **`smtencoding`** — translates precise assertions/expressions/distributions into Z3
  (`encode_*.ml`), including quantifier handling (`quantifiers_utils.ml`) and a check for whether
  a function is invertible (`invert_functions.ml`, used to decide if a change-of-variables rule
  applies) — bounded by `invert_functions_timeout`.
- **`solver`** — the proof search itself:
  - `state_t.ml` defines the goal type: `Λ ▹ Γ; P ⊢ Q`, i.e. a list of quantified identifiers
    `lambda` (universal/existential/conditioning, order matters — later ones may depend on
    earlier), a pure/sure context `gamma`, premise `p`, and goal `q`.
  - `step_output_monad.ml` — the `step_output`/`step_stmonad` result type used throughout: a
    step either makes `Progress` (returning a new state plus provenance `step_info`) or is
    `Unsolvable` with a `failure_reason` (see `state_t.ml`: `EVar`, `NotPrecise`, `SMTFailure`,
    `SMTNotValid`, ...).
  - `steps_spec/` — individual **rewrite rules** on goals, each in its own file (`and_split.ml`,
    `as_rewrite.ml`, `c_cons.ml`, `elim_persistent.ml`, `exists_premise.ml`,
    `frame_persistent.ml`, `remove_true.ml`, `remove_variables.ml`, `solve_true.ml`,
    `sure_q.ml`). These are the semantically meaningful proof rules; new inference rules for the
    logic go here.
  - `normalizing_steps.ml` — steps that are always sound/invertible and applied eagerly to a
    fixed point (`apply_normalizing_steps`) before anything else, in a specific fixed order
    (comment in the file explains the ordering constraints, e.g. `frame_persistent` before
    `elim_persistent`).
  - `solve_steps.ml` — non-invertible, goal-directed steps applied based on the shape of `Q`
    (`make_step_q`).
  - `distr_matching/` — justifying a goal `e ~ µ` from the premise (syntactic equality, constant
    expressions, UNIF-TRANS, push-forward, joint push-forward), one file per rule. Its directory
    module `distr_matching.ml` (no `.mli`: its top level is the interface) is the only part visible as `Solver.Distr_matching`: it exports
    `distr_match`, `distr_match_result` (`{ matched; frame; unifiers }`), `find_matching_distr`,
    `find_joint_push_forward_match`, and `Test_hooks`, which exposes individual rules
    (`push_forward`, `joint_push_forward`) to unit tests only; solver code must not use it.
  - `unifiers.ml` — the `unifier` type (part of the proof state, recorded in `step_info`),
    applying unifiers, and `unify_distrs` (existential-variable unification against
    distributions, e.g. `z ~ U(n)` patterns, as tracked in `TODO.md`).
  - `solve_goal_precise.ml` — last resort: if the current goal is "precise" (see
    `precise_assertions`), hand off to Z3 via `smtencoding`.
  - `solver_search.ml` — top-level fixpoint loop: normalize → try `make_step_q` (recurse on
    progress) → try instantiating a conditioning over its (bounded) support → fall back to Z3.
    This order is deliberate; read it before changing control flow.
  - `solver_interface.ml` — glue consumed by `bin/main.ml`: `goal_of_parsed_file`,
    `solver_search_timed`.
- **`local_config`** — a single global mutable config (`Local_config.global`), populated once
  from CLI args in `main.ml` (`Local_config.init`) and read anywhere via `Local_config.get ()`.
  Holds solver timeouts, `instantiation_max_size` (bound on how large a conditioning variable's
  domain can be before instantiation is refused), and debug-print flags. Don't add ad hoc global
  refs elsewhere — extend this record instead.

### Executables (`probi/bin/`)

- `main.ml` (public name `main`) — the primary CLI entry point described above.
- `solve_precise.ml` / `test.ml` — secondary/experimental executables linking
  `precise_assertions` directly; smaller in scope than `main`.

### Input file format (`test-inputs/*`)

Plain text files, no extension, sections separated by a line of just `%`:

```
<comment>
<variable declarations: `name : type [@universal|@prob]`>
%
<distribution definitions: `name := <dist-expr>`>
%
<assertion definitions: `name := <assertion>`>
%
<premise assertion> |- <goal assertion>
```

Variables default to program variables unless annotated `@universal` (universal quantification)
or `@prob` (probability-typed real used inside a `Ber(p)`-style parametrized distribution).
`{i}` on an expression (in `|e|`, `(e ~ mu)`, `own(e)` and relational operands) is a world index
(inherited from Bluebell's binary goals, currently not supported in the solver); it is optional
and defaults to 1. See `test-inputs/otp-unary` for a minimal example and `test-inputs/` generally for
the corpus of proof goals this solver is developed against (`TODO.md` tracks which are
proved/still open and why).

## Project status and conventions

- `TODO.md` is the actual living roadmap: it tracks which proof rules/features are implemented,
  which `test-inputs/*` cases pass, and *why* specific ones are still open (read it before
  assuming a test input "should" already succeed — several are intentionally-open research
  questions, e.g. `ot-indep-fixed`, `otp-binary`). Update it when you add/fix a rule or resolve a
  test input, rather than tracking that state elsewhere.
- keep top-level bullet points in `TODO.md` short and concise. Detailed explanations of design
  decision can go either in module/function docstring, or in sub-points
- Whenever an `.ml` module has a matching `.mli`, treat the `.mli` as the intended
  public contract for that module; keep both in sync when changing signatures.
- `Local_config.get()` header comment notes it was "Generated with Claude Sonnet 4.6" — it's
  fine to keep extending this file the same way (single global config record + cmdliner term).
- New solver rules belong in `solver/steps_spec/` (one file per rule) and get wired into either
  `normalizing_steps.ml` (if unconditionally sound/invertible) or `solve_steps.ml`/
  `solver_search.ml` (if goal-directed/non-invertible) — don't special-case new logic directly
  inside `solver_search.ml`'s main loop.
