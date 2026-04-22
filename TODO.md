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
  - [ ] remove more variables (eg. universal that are equal to something?)
  - [ ] TODO encode `eta(v) != 0` => `P(v) ⊢ Q(v)` (currently proves for all `v` period, including null-prob ones)
- [ ] evars
  - [x] matching
    - [ ] improve `Solver.Assertions_utils.are_expr_equal`
    - [x] as-rewrite
    - [ ] magic for product distributions and marginals
    - [x] change of variable for uniform distributions (match `z ~ U(n)` to `x ~ U(n)` with the side condition `|z = (x + y) % n| * own(y)`)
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
    - how does this interact with existentials? I think I have to force a unique resolution (which is bad because one side may not have enough information to resolve the existential)
- [x] frame inference
  - [x] le with randomized universal variables
  - [x] search for irrelevant *-disjuncts in P

# TODO list
- [x] existential through conditioning: allow to instantiate a conditioning through an existential, but enforce the same unification across all instantiations
- [ ] implement `marginal(mu)[i] = mu'` as a kind of distribution itself and not as something special in `expr`
- [x] remove variables starting from `Q` and constructing the set of "reachable" variables from there
- [ ] better existential matching through marginals constraints
- [x] use unique global counter to make sure fresh names are fresh even comparing to stuff that existed previously/will exist in the future
- [x] `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- [ ] split pair equalities (?)

- [x] extend types: bounded integers
  - [x] support in ast and parser
  - [x] support in SMT and make leaf prob_space (is there anything to do?)
  - [x] typecheck of expr in assertions (after support in ast)

- [ ] complex distributions
  - [ ] more primitive distributions
  - [ ] define the language
  - [ ] typechecking

- [ ] conditioning syntax (allow `P` to depend on `v`)

# Test inputs
- [x] [conditional-indep](test-inputs/conditional-indep): conditionals instantiation
- [x] [ot-indep](test-inputs/ot-indep): invalid
- [x] [ot-indep-inspired](test-inputs/ot-indep-inspired): match otp + instantiation through existentials
- [ ] [ot-indep-fixed](test-inputs/ot-indep-fixed): match otp + complex distribution unification
- [ ] [otp-binary](test-inputs/otp-binary): invalid and idk if it can be fixed
- [x] [otp-unary](test-inputs/otp-unary): basic
- [x] [otp-unary-scale-out](test-inputs/otp-unary-scale-out): basic (performance: conditionals instantiation)
- [x] [otp-unary-scale-up](test-inputs/otp-unary-scale-up): basic (performance: conditionals instantiation)
- [x] [ot-unif](test-inputs/ot-unif): either frame inference or match_uniform_transform
- [ ] [pir-indep](test-inputs/pir-indep): matching existential otp through marginals
- [x] [pir-unif](test-inputs/pir-unif): split ∧ and solve precise
- [x] [von-neumann-extractor](test-inputs/von-neumann-extractor): matching existential
- [ ] [von-neumann-extractor-obiwan](test-inputs/von-neumann-extractor-obiwan): MUCH smarter distribution matching/unification
