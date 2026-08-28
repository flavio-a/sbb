# Current timeline
- [x] best-effort ∧-elimination
  - [x] transform `|.| ∧ P` -> `|.| * P`
  - [x] transform `x1 ~ mu1 ∧ x2 ~ mu2` -> `(x1, x2) ~ mu12` with the right constraints on `mu12`
    - [x] add and existential quantifier around the new distribution
  - [x] top-level ∧ on the rhs becomes two goals (rule)
- [ ] normalizing (invertible) rules
  - [x] top-level ∧ on the rhs becomes two goals (rule)
  - [x] remove existential quantifiers in the premise
    - [x] move universal constraints to the premise
  - [x] simplify expressions
  - [ ] split *-conjuncts on (program) variables
  - [x] remove more variables (eg. universal that are equal to something?)
  - [ ] TODO encode `eta(v) != 0` => `P(v) ⊢ Q(v)` (currently proves for all `v` period, including null-prob ones)
- [ ] evars
  - [x] matching
    - [ ] improve `Solver.Assertions_utils.are_expr_equal`
    - [x] as-rewrite
    - [ ] magic for product distributions and marginals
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
  - [ ] eager conditioning to solve `?` guards?
    - this is probably equivalent to adding (separate) ownership of the conditioned variable, which is very strong
  - [ ] incorporate frame inference
    - [x] can definitely use it before sending to SMT-solver with no consequence
    - [ ] can I use it during the search when `Q` is a *-disjunct?
      - unlikely because syntactic frame inference is too weak
      - however, if `Q = Q_1 * Q_2` and `Q_2` is not precise, solving first `P ⊢ Q_1` and then using frame inference to get to `Q_2` may work
  - [ ] prove pure/sure facts in `Q` independently and add them in `P` for the rest
    - basically code `P ⊢ |E<i>| * Q` iff `P ⊢ |E<i>|` and `P * |E<i>| ⊢ Q`
    - how does this interact with existentials? I have to force a unique resolution (which is bad because one side may not have enough information to resolve the existential)
  - [ ] add a (backtracking) step that tries to match `e ~ mu` with `e' ~ mu'` when there exists a function `f`  not necessarily invertible such that `e = f(e')`
- [x] frame inference
  - [x] le with randomized universal variables
  - [x] search for irrelevant *-disjuncts in P

# TODO list
- [x] move non-program variables from `parsed_file.variables_types` to `lambda` (so all remaining variables in `parsed_file.variables_types` are program variables)
  - [x] implement this change in the types
- [x] existential through conditioning: allow to instantiate a conditioning through an existential, but enforce the same unification across all instantiations
- [x] implement `marginal(mu)[i] = mu'` as a kind of distribution itself and not as something special in `expr`
  - [x] add `marginal(mu)[i]` in `distribution`
  - [x] add an `EqualDistributions` kind of `expr`
  - [x] add rewriting for `EqualDistributions`
- [x] remove variables starting from `Q` and constructing the set of "reachable" variables from there
- [ ] better existential matching through marginals constraints
  - [ ] arbitrary length tuples, normalize tuples of tuples
  - [ ] split pair equalities
  - [ ] match distribution of pairs against separate distributions for `fst` and `snd`
  - [x] implement `P ⊢ |E<i>| * Q` iff `P ⊢ |E<i>|` and `P * |E<i>| ⊢ Q`, but with constraints on evars
- [ ] introduce delayed variable changes in `P` when consuming `own(x)`.
  * when I have `own(x) * P ⊢ own(x) * Q` with `P : precise` but `Q` not precise, I can apply any variable change in `P` that depends on `x` being deterministic _before_ consuming the resource `own(x)`. Of course I want to delay this variable change. To do so, I need:
  - [ ] to remember that I can still use `own(x)` for a variable change (easy)
  - [ ] to force a uniform variable change on _all_ cases (including the ones that didn't need a variable change)
  - sanity check: `c ~ flip * |e = c ^ d| * d ~ flip` should not entail `c ~ flip * |e = c ^ d| * (d ~ flip ∧ e ~ flip)`
- [x] use unique global counter to make sure fresh names are fresh even comparing to stuff that existed previously/will exist in the future
- [x] `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- [ ] better substitution: currently if `false = ¬d`, `¬d` doesn't get replaced by `false`. Ideally I should observe that `false = ¬d` can be rewritten as `d = true`

- [x] extend types: bounded integers
  - [x] support in ast and parser
  - [x] support in SMT and make leaf prob_space (is there anything to do?)
  - [x] typecheck of expr in assertions (after support in ast)

- [ ] complex distributions
  - [ ] more primitive distributions
  - [ ] define the language
  - [ ] typechecking

- [x] constant value distributed as delta
  - [x] delta of concrete values
  - [x] delta of variable (should do some typechecking/more refined types)

- [ ] support for mixed expressions (aexpr/bexpr nested) in the parser
- [ ] remove indexes
- [ ] use smtlib

# Test inputs
- [x] [conditional-indep](test-inputs/conditional-indep): conditionals instantiation
- [x] [multiparty-sum-psl](test-inputs/multiparty-sum-psl)
- [ ] [multiparty-sum-bluebell](test-inputs/multiparty-sum-bluebell): distributions push-forward with functions (the body of the conditioning it can prove)
- [x] [ot-indep](test-inputs/ot-indep): invalid
- [ ] [ot-indep-inspired](test-inputs/ot-indep-inspired): match otp + instantiation through existentials.
  Regressed by the smtml migration (was [x] under Z3): needs
  `Invert_functions.is_invertible` to prove `(m0 + ...) % 32` invertible in a
  bounded var with an *unbounded* Int parameter (`m0`) inside the modulus.
  This requires Euclidean `%` throughout (`f`'s own re-encoding of the source
  expression *and* `f_inv`'s wraparound correction), which is mathematically
  correct (hand-verified: `a=1, a_m=-1, b=0` is a valid witness) but smtml has
  no `Ty.Binop` reaching Z3's native `mk_mod` -- only the truncating `Rem` --
  so `Encode_expr`/`Invert_functions` both synthesize Euclidean mod via
  `ite(Rem e n < 0, Rem e n + n, Rem e n)` (`Smt_utils.mk_euclid_mod`). That
  synthesized form is provably equivalent but empirically much harder for
  Z3's nonlinear-arithmetic/quantifier-instantiation heuristics once two
  occurrences compose (exactly what the round-trip check needs): confirmed
  `` `Unknown`` (not `` `Unsat``, so not a false rejection of the math, just
  incompleteness) even at a 120s timeout, well past what's practical as a
  real solver budget. See
  `probi/test/smtencoding/test_invert_functions.ml`'s
  "otp-unary-scale-up: (k + m) % 32, solving for k" test, which pins this
  exact shape and its `Unknown`/`false` verdict. Fixing this for real needs
  either smtml exposing its already-implemented-per-backend `mod_` (see
  `z3_mappings.ml`) through the public `Ty.Binop` API, or a smarter SMT
  encoding of the round-trip check that avoids composing two synthesized
  Euclidean mods -- neither attempted here.
- [ ] [ot-indep-inspired2](test-inputs/ot-indep-inspired2): delayed change of variable
- [ ] [ot-indep-fixed](test-inputs/ot-indep-fixed): this is actually the hardest input by far (I'm not even sure how to solve it on paper without going down to the model)
- [ ] [otp-binary](test-inputs/otp-binary): invalid and idk if it can be fixed
- [x] [otp-unary](test-inputs/otp-unary): basic
- [x] [otp-unary-scale-out](test-inputs/otp-unary-scale-out): basic (performance: conditionals instantiation)
- [x] [otp-unary-scale-up](test-inputs/otp-unary-scale-up): basic (performance: conditionals instantiation)
- [x] [ot-unif](test-inputs/ot-unif): either frame inference or match_uniform_transform.
  At the smtml migration's default test-suite budget
  (`--invert-functions-timeout=2000`, same as pre-migration), this now
  regresses to `Unsolvable: SMTFailure` -- same root cause as
  ot-indep-inspired above (composing two `Smt_utils.mk_euclid_mod`-synthesized
  Euclidean mods is harder for Z3 to decide than the old native `mk_mod`
  was), but here the query is *just* slow rather than genuinely intractable:
  it reliably returns `Solved` again at a 30s timeout (confirmed directly,
  ~35s wall time), matching
  `probi/test/smtencoding/test_invert_functions.ml`'s "ot-unif" test, which
  already pinned a 30s timeout for this exact shape before this migration
  (its own comment already documented a similar 1s-default false-negative
  under the old Z3 code). Left at `[x]` since the verdict itself is still
  correct given enough budget -- purely a timing regression, not a proof
  regression. Not baked into `test-all-inputs.sh`'s timeout: bumping that
  script's shared timeout enough to cover this pushes every *genuinely*
  unsolvable case (eg. ot-indep, multiparty-sum-psl) to also burn the full
  budget before giving up, ballooning the whole suite's runtime far more than
  it's worth for one input.
- [ ] [pir-indep](test-inputs/pir-indep): matching existential otp through marginals
- [x] [pir-unif](test-inputs/pir-unif): split ∧ and solve precise
- [x] [von-neumann-extractor](test-inputs/von-neumann-extractor): matching existential
- [ ] [von-neumann-extractor-obiwan](test-inputs/von-neumann-extractor-obiwan): distributions push-forward with functions
