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
  - [ ] split *-conjuncts on (program) variables
  - [ ] TODO encode `eta(v) != 0` => `P(v) |- Q(v)` (currently proves for all `v` period, including null-prob ones)
- [ ] evars
  - [x] matching
    - [ ] improve `Solver.Assertions_utils.are_expr_equal`
    - [x] as-rewrite
    - [ ] magic for product distributions and marginals
  - [x] unification
- solver
  - [x] something
  - [x] bugfix for *-conjuncts (idk exactly the problem but there is some)
- [x] frame inference
  - [x] le with randomized universal variables
  - [x] search for irrelevant *-disjuncts in P

# TODO list
- [ ] conditioning syntax (allow `P` to depend on `v`)
- [x] `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- [ ] split pair equalities (?)

- [ ] extend types: bounded integers
  - [x] support in ast and parser
  - [ ] support in SMT and make leaf prob_space (is there anything to do?)
  - [ ] typecheck of expr in assertions (after support in ast)

- [ ] complex distributions
  - [ ] more primitive distributions
  - [ ] define the language
  - [ ] typechecking
