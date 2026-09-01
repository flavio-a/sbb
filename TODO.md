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
  - [ ] split *-conjuncts on (program and existential) variables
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
  - [x] split pair equalities
  - [ ] match distribution/equality of pairs against separate `fst` and `snd`
    - [x] extend `find_matching_distr_pair_split` to an unresolved existential
      `mu` (matching each half against a fresh existential and instantiating
      `mu` to their `IndepProd` is sound in isolation, but unconditionally
      caused a search blow-up on `ot-indep-fixed` -- fixed by threading an
      `evar_split_budget : int` through `find_matching_distr_equality`,
      spent by one per nested existential-driven split, currently set to `1`
      at both of its call sites)
      - [ ] `evar_split_budget = 1` is confirmed empirically safe (full
        corpus regression clean, `ot-indep-fixed` still fails in ~0ms rather
        than hanging) but is NOT enough depth for real cases --
        `test-inputs/temp/ot-indep-fixed-half-1-1` needs budget 2 to fully
        solve, and budget 2 was tried and found unsafe (it reproduces a
        smaller-scale version of the same hang, driven by
        `match_unif_transform_check_determinism` re-entering
        `find_matching_distr_equality` at full budget for every UNIF-TRANS
        candidate it checks, not by nesting inside
        `find_matching_distr_pair_split`'s own recursion). Actually fixing
        this needs either breaking the `merge_and_dist` ↔ pair-split
        oscillation directly (rather than just bounding it), or giving
        `match_unif_transform_check_determinism`'s search its own tighter
        budget separate from the two genuine top-level entry points.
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
- [x] constant value distributed as delta
  - [x] delta of concrete values
  - [x] delta of variable (should do some typechecking/more refined types)

- [x] support for mixed expressions (aexpr/bexpr nested) in the parser
- [ ] remove indexes
- [ ] use smtlib (blocked, see branch `smtml`)

- [ ] make `test-inputs/temp/multiparty-sum-bluebell-conditioning-match` work

## Plan for multiparty-sum-bluebell-conditioning-match
Two big steps
1. better equality with pairs/tuples
  - [ ] arbitrary length tuples, normalize tuples of tuples
  - [x] split tuples equalities, eg. `(x1, x2) = (v1, v2)` into `(x1 = v1) /\ (x2 = v2)`
  - [ ] match distribution/equality of pairs against separate `fst` and `snd`
2. match a distribution through a function (backtracking step?)
  - example: `(x1, x2, x3) ~ mu123` should match `(x1, x2 + x3 % 101) ~ ?mu`
  - [ ] this requires finding that `(x1, x2 + x3 % p)` is a function of `(x1, x2, x3)`
  - [ ] this also requires unifying `?mu` with `mu123 >= \(x1, x2, x3) -> (x1, x2 + x3 % 101)`. In particular, I need a syntax to express that.
    - CANDIDATE: `Bind("x", mu, expr["x"])`. This is the distribution of `expr` when `"x"` is bound to the output of `mu`. Standard monadic bind.

# Test inputs
- [x] [conditional-indep](test-inputs/conditional-indep): conditionals instantiation
- [x] [multiparty-sum-psl](test-inputs/multiparty-sum-psl)
- [ ] [multiparty-sum-bluebell](test-inputs/multiparty-sum-bluebell): distributions push-forward with functions (the body of the conditioning it can prove)
- [x] [ot-indep](test-inputs/ot-indep): invalid
- [x] [ot-indep-inspired](test-inputs/ot-indep-inspired): match otp + instantiation through existentials
- [ ] [ot-indep-inspired2](test-inputs/ot-indep-inspired2): delayed change of variable
- [ ] [ot-indep-fixed](test-inputs/ot-indep-fixed): this is actually the hardest input by far (I'm not even sure how to solve it on paper without going down to the model)
- [ ] [otp-binary](test-inputs/otp-binary): invalid and idk if it can be fixed
- [x] [otp-unary](test-inputs/otp-unary): basic
- [x] [otp-unary-scale-out](test-inputs/otp-unary-scale-out): basic (performance: conditionals instantiation)
- [x] [otp-unary-scale-up](test-inputs/otp-unary-scale-up): basic (performance: conditionals instantiation)
- [x] [ot-unif](test-inputs/ot-unif): either frame inference or match_uniform_transform
- [ ] [pir-indep](test-inputs/pir-indep): matching existential otp through marginals
- [x] [pir-unif](test-inputs/pir-unif): split ∧ and solve precise
- [x] [von-neumann-extractor](test-inputs/von-neumann-extractor): matching existential
- [ ] [von-neumann-extractor-obiwan](test-inputs/von-neumann-extractor-obiwan): distributions push-forward with functions
