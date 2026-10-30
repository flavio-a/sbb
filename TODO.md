# Current timeline
- [x] best-effort ∧-elimination
  - [x] transform `|.| ∧ P` -> `|.| * P`
  - [x] transform `x1 ~ µ1 ∧ x2 ~ µ2` -> `(x1, x2) ~ µ12` with the right constraints on `µ12`
    - [x] add and existential quantifier around the new distribution
  - [x] top-level ∧ on the rhs becomes two goals (rule)
- [ ] normalizing (invertible) rules
  - [x] top-level ∧ on the rhs becomes two goals (rule)
  - [x] remove existential quantifiers in the premise
    - [x] move universal constraints to the premise
  - [x] simplify expressions
    - [x] modular arithmetic: drop inner `% p` under an outer `% p` through `+`, `-`, `*` (`ir/expr_simplifications/mod_arith.ml`; further domain-specific rewrites go there)
  - NOT DOING: split *-conjuncts on (program and existential) variables
  - [x] remove more variables (eg. universal that are equal to something?)
  - [ ] encode `eta(v) != 0` => `P(v) ⊢ Q(v)` (currently proves for all `v` period, including null-prob ones)
- [ ] evars
  - [x] matching
    - [ ] improve `Solver.Assertions_utils.are_expr_equal`
    - [x] as-rewrite
    - [x] magic for product distributions and marginals
    - [x] change of variable for uniform distributions (match `z ~ U(n)` to `x ~ U(n)` with the side condition `|z = (x + y) % n|` and `y` deterministic)
  - [x] unification
- solver
  - [x] something
  - [x] bugfix for *-conjuncts (idk exactly the problem but there is some)
  - [x] less eager existential lifting
    - this allows more conditionals to be instantiated
    - but if I don't lift existentials around conditionings the frame is not precise
  - [x] conditional instantiation but carry existential unifications across cases
    - [x] make sure the unification doesn't depend on the condition variable
      - the unification can't contain the condition variable because it's been erased
  - NOT DOING: eager conditioning to solve `?` guards
    - this is probably equivalent to adding (separate) ownership of the conditioned variable, which is very strong
  - [ ] incorporate frame inference
    - [x] can definitely use it before sending to SMT-solver with no consequence
    - NOT DOING: can I use it during the search when `Q` is a *-disjunct?
      - unlikely because syntactic frame inference is too weak
      - however, if `Q = Q_1 * Q_2` and `Q_2` is not precise, solving first `P ⊢ Q_1` and then using frame inference to get to `Q_2` may work
  - [x] prove pure/sure facts in `Q` independently and add them in `P` for the rest
    - basically code `P ⊢ |E<i>| * Q` iff `P ⊢ |E<i>|` and `P * |E<i>| ⊢ Q`
    - how does this interact with existentials? I have to force a unique resolution (which is bad because one side may not have enough information to resolve the existential)
  - [x] match `e ~ µ` with `e' ~ µ'` when there exists a function `f` not necessarily invertible such that `e = f(e')`
    - `Solver.Match_push_forward`, answering `µ = Bind(x, µ', f(x))`, simplified (`Ir.Distribution.simplify_distribution`): the identity answers `µ'`, a projection its factor/marginal, a tuple of projections over a product the product in the tuple's shape. The identity is offered like any function; `find_matching_distr` tries equality first anyway
    - when `e' ~ µ'` appears directly in P, applies `e' ~ µ' |- e ~ Bind(x, µ', f(x))` (sound but loses information), then usual matching facility
    - when `e' ~ µ'` appears as a conditioning, requires `f` to be injective (invertible on the image)
      - [ ] improve this to use C-FUSE and "marginals", see handwritten notes
    - [x] wired two ways, chosen by `--push-forward`. `inline`: one more rule in `find_matching_distr`, last, and as a second pass so it stays last across the whole premise. `backtracking`: `Solver.Push_forward_step` enumerates one candidate per (Q-conjunct, premise conjunct) pair and `Solver_search` takes the first whose subtree closes
      - `backtracking` only offers matches the ordinary rules cannot make. Offering the others repeats a step the search already took, and does not terminate when that step makes no progress on its own
      - on the corpus it solves everything `inline` does, and leaves `multiparty-sum-bluebell` and `otp-binary-simpl` on the path they took before the rule existed -- it only fires where the ordinary rules are stuck. Slower on the goals where it does fire (`ot-indep-inspired` 0.6s -> 2.7s), since a dead end is explored before being abandoned. It is the default
      - [ ] think is backtracking is actually useful (if `e = f'(e')` and `e' ~ µ`, is it possible that `e'' ~ µ''` separately in `P` with `e = f''(e'')`? Maybe it's unsat)
    - [x] joint push-forward: `e` a function of variables owned by *several* `*`-leaves, `x1 ~ µ1 * ... * xn ~ µn |- e ~ Bind(x, µ1 ⊗ ... ⊗ µn, e[xi := πi x])`. `Solver.Match_joint_push_forward`, the tuple then goes through the single-leaf push-forward
      - wired only when `Q` is exactly one `e ~ µ` (`Solve_steps.make_step_q`), after the ordinary search; off under `--push-forward off`. Solves `trichina-gate` and `isw-gate-bool`
      - requires ≥ 2 leaves, so it is disjoint from the single-leaf rule and its `--push-forward` wirings
      - a target that is the tuple of the leaves (any order/nesting) is answered by their product, through the simplification of the push-forward's answer; it beats indep-split to it with the same instantiation
      - [ ] fires before indep-split and the backtracking push-forward, so on `isw-gate-bool` the `((a0 ⊕ a1), (b0 ⊕ b1)) ~ mu_own` goal commits `mu_own` to `Bind(x, Ber ⊗ Ber, fst x ⊕ snd x) ⊗ Bind(...)` (the simplification splits the product) where indep-split would answer `Ber ⊗ Ber`; the sibling instantiation branches sharing `mu_own` are split by `split_indep_prod_q` and go to Z3 per half. What is missing is semantic, not syntactic: `Bind(x, Ber ⊗ Ber, fst x ⊕ snd x) = Ber`, UNIF-TRANS's knowledge
      - a premise conditioning `C eta -> v . |E = v| * B` is a leaf `E ~ eta` too, consumed whole (no injectivity needed, unlike through C-CONS); several partition expressions of one conditioning share a component, the `Bind` body reads them as the same projection. Not exercised by the corpus
      - [ ] offer it for `*`-conjuncts / as a pass of `find_matching_distr`. Consumes several leaves, so as backtrackable alternatives like `Push_forward_step`
- [ ] `ot-unif` intermittently answers `SMTFailure` after ~32s instead of solving in ~6s
  - not seen since the inverse's coefficients are bounded and `ot-unif` declares its integers `Int[4]`: it solves in ~0.15s, without the 3s `unknown` it used to pay
- [ ] `ot-indep-inspired` takes either ~0.3s or ~3.3s depending on the build, not on the code path
  - with the inverse's coefficients bounded it takes ~0.24s; whether the coin flip is gone has not been measured
  - one UNIF-TRANS query (is `m0 + (vq ? x : r0) % 32` invertible in `x`: no) is answered `unsat` by Z3 in 0.08s in some binaries and hits the 3s `invert_functions_timeout` (`unknown`) in others; the 17 queries asked are the same. Adding an unrelated print to the binary flips it. Z3's quantified mod-arithmetic is fragile, not the solver
  - roughly 1 run in 10, in every `--push-forward` mode (1/15 with `off`, 2/15 with `backtracking`), so it is not the push-forward step
  - a Z3 coin flip on a query that runs out the whole `--invert-functions-timeout`: raising the budget to 8s does not help, it only makes every run proportionally slower. The 3s of `invert_functions_timeout` reduces the rate rather than removing it
  - `check-no-regression.sh` reports it as a regression when it happens
- [x] invertibility: split the inverse search (`Invert_functions.search_inverse`) from checking a candidate (`check_candidate`)
  - the search shares one affine inverse between several concrete moduli, with coefficients bounded by the smallest; the check is quantifier-free and takes the modulus as a Z3 term, so it can be symbolic
  - `is_invertible` runs only the search, at the modulus of `x`'s type: at a concrete modulus SAT is already a proof
- [x] symbolic sizes: `n : Int @size`, `Int[n]`, `U(n)`, `% n` (`otp-unary-scale-up-symbolic`, `ot-unif-symbolic` solved)
  - `int_bound = BConst | BVar` in `TIntegerBounded`/`Uniform`; a size is a `VarSize` in the IR and a `QISize` in Λ, with `n >= 1` in the premise; never rewritten, never sampled, kept alive in Λ by the types mentioning it
  - invertibility with a size in the query: search at the concrete `--invert-functions-symbolic-moduli` (default 5,7,8), then `check_candidate` against `n`; only the check is a proof
  - every site needing a concrete bound declines on a `BVar` (finite supports, instantiation, frame search, the probability of `U(n)`); design and experiments in `.claude/docs/symbolic-integer-sizes.md`
- [ ] invertibility search over several moduli: bound the coefficients by `B = Σ |literals of f|`, not by the smallest modulus, and choose moduli with `lcm > 2B`
  - today `(x + 5) % M` at `{3, 4, 5}` finds no inverse: `-5` is outside `[-2, 2]`; only the multi-modulus search is affected, which `is_invertible` runs when a size is symbolic
  - probes fix the coefficients only mod the lcm, so a fixed modulus set always misses some inverse; an inverse valid at a symbolic `M` has slopes ±1 and constants that are signed sums of `f`'s literals, so `B` covers it
- [ ] infer `Int[N]` for `x` from `x ~ µ` with `µ : Distr(Int[N])`, or from `x ~ U(N)`
  - today the inputs declare it (`ot-unif`, `otp-unary-scale-up`); an `Int` param leaves the invertibility query unbounded, which is slower and less stable at a concrete modulus and makes the check against a symbolic one fail
  - independent of the rest of the symbolic-sizes work
- [x] frame inference
  - [x] le with randomized universal variables
  - [x] search for irrelevant *-disjuncts in P

# TODO list
- [x] move non-program variables from `parsed_file.variables_types` to `lambda` (so all remaining variables in `parsed_file.variables_types` are program variables)
  - [x] implement this change in the types
- [x] existential through conditioning: allow to instantiate a conditioning through an existential, but enforce the same unification across all instantiations
- [x] implement `marginal(µ)[i] = µ'` as a kind of distribution itself and not as something special in `expr`
  - [x] add `marginal(µ)[i]` in `distribution`
  - [x] add an `EqualDistributions` kind of `expr`
  - [ ] add rewriting for `EqualDistributions`
  - [x] more in general, add a "simplify distribution" step, analogous to simplify_expr: `Ir.Distribution.simplify_distribution`, purely syntactic (no SMT)
    - `Bind` of identity to `mu`; `Bind` of `Bind` flattened; `Bind` of a tuple over a product whose halves read disjoint factors to a product of `Bind`s; `Bind` of a projection into a product to the subtree; `Bind` of projections to `Marginal` (order-preserving, only when the marginal's packing has the body's type); `Marginal` of `Marginal`, of a product, of every leaf
    - run only on the answer of `Match_push_forward.push_forward`, ie. where a `Bind` is born
    - [ ] run it over P and Q as a normalizing step too, so distributions arriving by substitution (evar bindings) or from the input file get it. Measure the cost first
- [x] remove variables starting from `Q` and constructing the set of "reachable" variables from there
- [ ] better existential matching through marginals constraints
  - [ ] arbitrary length tuples, normalize tuples of tuples
  - [x] split pair equalities
  - [x] match distribution/equality of pairs against separate `fst` and `snd`
    - done at the goal level, in two rules. `Ir.Transformations.split_indep_prod`
      always rewrites `E ~ µ1 ⊗ µ2` in `Q` into `fst E ~ µ1 * snd E ~ µ2` (the
      two are the same assertion, so it is a normalizing step);
      `Solver.Indep_split_step` offers `?µ := ?µ1 ⊗ ?µ2` for a pair-typed evar
      as a backtracking alternative, which triggers the rewrite.
    - the split is guarded, since it is not invertible and a dead end is
      expensive: `Indep_split_step.guard_both` asks that the ordinary search
      match both projections, recursing into one that is itself pair-typed.
      The guard is a parameter, so swapping it is a one-line change.
    - `guard_either` is written and measured, and is not the default. It changes
      no verdict; it costs `ot-indep-fixed` 0.032s -> 0.050s while offering the
      same candidates, because `&&` stops when the first projection fails while
      `||` must go on and pay the second one's invertibility queries. It admits
      candidates on `multiparty-sum-bluebell` alone, where `guard_both` admits
      none.
  - [x] implement `P ⊢ |E<i>| * Q` iff `P ⊢ |E<i>|` and `P * |E<i>| ⊢ Q`, but with constraints on evars
  - [x] match `fst` and `snd` against conditionings, not only plain `E ~ µ`
    - free with the goal-level split: a half is a `*`-conjunct, so
      `find_matching_distr` may answer `DMConditioning` for it, which the
      match-level split had to refuse.
  - [x] `pir-indep`: `(q10, q11) ~ ?µ` needs a change of variable through a
    non-deterministic `i0`/`i1` (`q10 = v0 ⊕ i0`), which UNIF-TRANS declines
    - solved once `(i0, i1)` is instantiated: a conditioning is matched through
      the sure equalities of its body (`|q10 = ¬v0|` reads `q10` as `¬v0`, an
      invertible function of the binder), not only through its partition
      expressions. The match reports the reading `r`, and C-CONS relates the
      goal's binder `w` to P's `v` by the hypothesis `[w = r]` in Γ, which
      `As_rewrite` then substitutes -- no inverse is ever computed.
    - `[w = r]` is only sound when `r` is a function of `v` and quantified
      variables: against a conditioning, UNIF-TRANS runs with
      `allow_own_var_change` off, since a merely owned (still random) variable
      in `r` would give `w` different fibres than `v`
    - still not before the instantiation: `q10 = v0 ⊕ fst(vq)` with `vq` the
      pair-typed conditioning variable, and `Invert_functions` declines any
      pair-typed variable (see below)
  - [ ] split a pair-typed *conditioning*, not only a `Dist` leaf
    - the equivalent of `E ~ µ1 ⊗ µ2 ⊣⊢ fst E ~ µ1 * snd E ~ µ2` is
      `C µ1 ⊗ µ2 -> (v1, v2) . P ⊣⊢ C µ1 -> v1 . C µ2 -> v2 . P`, but `*` is
      commutative while the order of two conditionings matters a lot to the
      solver, so both orders would have to be tried.
- [ ] `solve_goal_precise` can hang (not time out) on a precise goal of modest size.
  - Repro: with `mu0, mu1 : Distr(Int[32])` universal, `P = m0 ~ mu0 * m1 ~ mu1 * d ~ Ber(0.5) * r0 ~ U(32) * r1 ~ U(32) ⊢ ((r1, r0), ¬d) ~ U(32) ⊗ U(32) ⊗ Ber(0.5)` runs for minutes with no output
  - needs either a size guard before encoding, or a wall-clock budget around the whole of `solve_goal_precise`.
- [ ] `Smtencoding.Invert_functions` raises on pair types instead of declining
  - `mk_constraint_of_type` and `declare_f_inv` both `failwith` on `TPair`
  - reachable from UNIF-TRANS: `check_mu_uniform` answers `TPair` for an `IndepProd` of uniforms, and `check_f_inv` then asks about a pair-typed variable. `is_injective` guards against it, `check_f_inv` does not
- [ ] nothing rejects a distribution with empty support, e.g. `U(0)`
  - `all_support` of it is `[]`, so the induced `prob_space` has no atoms and
    total mass 0 instead of 1 — silently, since the machinery only guards
    against zero-*probability* atoms, not absent ones
  - `Distribution.support_of_values` inherits this: on an empty list it answers
    `FSBoolean (false, false)` / `FSInteger []` rather than failing
  - probably wants rejecting at construction (`U(n)` with `n <= 0`) rather than
    patching each consumer
- [ ] `Encode_distributions.probability_of_outcome` has no case for `DeltaV`/`DeltaI`
  - it raises `Failure` instead, so a `PreciseDist` leaf over a delta cannot be
    given a probability space at all
  - not currently reachable (`Match_distributions.constant_expr_distribution` is
    the only producer of `DeltaV`, and `unify_distrs` discharges it
    syntactically), but it blocks pinning the boolean-delta case in
    `test_leaf_prob_space.ml`
- [ ] introduce delayed variable changes in `P` when consuming `own(x)`.
  * when I have `own(x) * P ⊢ own(x) * Q` with `P : precise` but `Q` not precise, I can apply any variable change in `P` that depends on `x` being deterministic _before_ consuming the resource `own(x)`. Of course I want to delay this variable change. To do so, I need:
  - [ ] to remember that I can still use `own(x)` for a variable change (easy)
  - [ ] to force a uniform variable change on _all_ cases (including the ones that didn't need a variable change)
  - sanity check: `c ~ flip * |e = c ^ d| * d ~ flip` should not entail `c ~ flip * |e = c ^ d| * (d ~ flip ∧ e ~ flip)`
- [x] use unique global counter to make sure fresh names are fresh even comparing to stuff that existed previously/will exist in the future
- [x] `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- [ ] better substitution: currently if `false = ¬d`, `¬d` doesn't get replaced by `false`. Ideally I should observe that `false = ¬d` can be rewritten as `d = true`
- [ ] add a split in gamma for `e1 /\ e2` to become two separate entries
- [ ] in [pcol-entrpy-mixer-conditioned](test-inputs/temp/pcol-entrpy-mixer-conditioned), lift almost sure stuff outside the conditioning to enable rewrites
- [ ] [multiparty-sum-bluebell-inside-3](test-inputs/temp/multiparty-sum-bluebell-inside-3): probi/lib/smtencoding/invert_functions.ml, function `is_invertible`: support pair types in `y_vec` (if they are determinized it doesn't matter that they are a pair, just encode each as a separate variable)

- [x] extend types: bounded integers
  - [x] support in ast and parser
  - [x] support in SMT and make leaf prob_space (is there anything to do?)
  - [x] typecheck of expr in assertions (after support in ast)
- [x] constant value distributed as delta
  - [x] delta of concrete values
  - [x] delta of variable (should do some typechecking/more refined types)

- [x] support for mixed expressions (aexpr/bexpr nested) in the parser
- [x] make `{i}` annotations optional in the parser (default index 1)
- [ ] use smtlib (blocked, see branch `smtml`)

- [x] make `test-inputs/temp/multiparty-sum-bluebell-conditioning-match` work

## Plan for multiparty-sum-bluebell-conditioning-match
Two big steps
1. better equality with pairs/tuples
  - [ ] arbitrary length tuples, normalize tuples of tuples
  - [x] split tuples equalities, eg. `(x1, x2) = (v1, v2)` into `(x1 = v1) /\ (x2 = v2)`
  - [x] match distribution/equality of pairs against separate `fst` and `snd`
2. match a distribution through a function (backtracking step?)
  - example: `(x1, x2, x3) ~ µ123` should match `(x1, x2 + x3 % 101) ~ ?µ`
  - [x] this requires finding that `(x1, x2 + x3 % p)` is a function of `(x1, x2, x3)`
  - [x] this also requires unifying `?µ` with `µ123 >= \(x1, x2, x3) -> (x1, x2 + x3 % 101)`. In particular, I need a syntax to express that.
    - DONE: `Bind(x, µ, e)` in `Ir.Distribution`, IR-only (not writable in `test-inputs`). Build it with `mk_bind`
    - the body is a `Expr_gen.pure_expr`, so a distribution can never contain another one through an expression

# Known soundness gaps in `sure_q` (need a bigger refactor)

Both are about the `ExistsDefEq` branch of `Steps_spec.Sure_q.sure_q`, which
discharges a pure goal `[?x = R]` by substituting `?x := R` everywhere and
dropping the obligation as vacuous. Neither is triggered by the current corpus:
found while tracing `test-inputs/temp/ot-indep-fixed-half-1-1`, where the three
`[marginal(#mu)[i] = mu_own@i]` constraints produced by `merge_and_dist` are
eliminated this way (correctly, in that case) and the `mu_own@i` are then
dropped from `Λ` by `remove_variables`.

- [ ] `ExistsDefEq` does not check the order of `Λ` before substituting
  - `?x := R` is applied with no check that every free variable of `R` is
    quantified *before* `?x` in `Λ`.
  - benign in the trace above only because `mu_own@0..2` and `#mu` are a
    contiguous block of `∃` (which commute), even though `#mu` comes later.
  - unsound as soon as a `∀` or a `C v <- η` sits between `?x` and an evar
    occurring in `R`: the earlier evar then secretly depends on a variable
    chosen after it.
  - fix needs a real scope discipline on `Λ` (or hoisting the evar), not a
    local guard.
- [ ] the witness chosen by `ExistsDefEq` is never recorded in `step_info`
  - normalizing steps have type `goal -> step_output` and carry no
    `step_info`, so `?x := R` never reaches `info.unifiers`.
  - `instantiate_conditioning_var` relies on unifiers for evars above the
    conditioning being forced equal across all instantiation branches; an evar
    resolved by `sure_q` inside a branch bypasses that check entirely.
  - to confirm: build an input where an evar above a `C` is resolved by
    `sure_q` differently in two branches.
  - fix needs normalizing steps to thread `step_info` (i.e. `step` becomes
    `goal -> step_output step_stmonad` or similar).

# Test inputs
- [x] [conditional-indep](test-inputs/conditional-indep): conditionals instantiation
- [x] [conditional-indep-pair-wrong](test-inputs/conditional-indep-pair-wrong): invalid; the pair evar above the conditioning must not be split differently per branch
- [x] [isw-gate-bool](test-inputs/isw-gate-bool): a sample of the pairs of wires whose independence from `(a, b)` makes the gate 2-probing secure, each a pair of functions of separately owned bits: joint push-forward. Every pair tried solves; those through `c2` take 10-20s and are left out
- [x] [multiparty-sum-psl](test-inputs/multiparty-sum-psl)
- [ ] [multiparty-sum-bluebell-wrong](test-inputs/multiparty-sum-bluebell-wrong): invalid because it makes mu123 a product of m1 * mu23
- [ ] [multiparty-sum-bluebell](test-inputs/multiparty-sum-bluebell): doesn't work for now, the two parts are [conditioning-match](test-inputs/temp/multiparty-sum-bluebell-conditioning-match) and [inside](test-inputs/temp/multiparty-sum-bluebell-inside)
- [x] [ot-indep](test-inputs/ot-indep): invalid
- [x] [ot-indep-inspired](test-inputs/ot-indep-inspired): match otp + instantiation through existentials
- [ ] [ot-indep-inspired2](test-inputs/ot-indep-inspired2): delayed change of variable
- [ ] [ot-indep-fixed](test-inputs/ot-indep-fixed): this is actually the hardest input by far (I'm not even sure how to solve it on paper without full conditioning)
- [x] [otp-unary](test-inputs/otp-unary): basic
- [x] [otp-unary-scale-out](test-inputs/otp-unary-scale-out): basic (performance: conditionals instantiation)
- [x] [otp-unary-scale-up](test-inputs/otp-unary-scale-up): basic (performance: conditionals instantiation)
- [x] [ot-unif](test-inputs/ot-unif): either frame inference or match_uniform_transform
- [x] [pir-indep](test-inputs/pir-indep): matching existential otp through conditioning
- [x] [pir-unif](test-inputs/pir-unif): split ∧ and solve precise
- [x] [trichina-gate](test-inputs/trichina-gate): `own(a1 ∧ b1)` needs the joint push-forward of `a1 ~ flip * b1 ~ flip`
- [x] [von-neumann-extractor](test-inputs/von-neumann-extractor): matching existential
- [x] [von-neumann-extractor-obiwan](test-inputs/von-neumann-extractor-obiwan): distributions push-forward with functions, through a conditioning
