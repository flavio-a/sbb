# Current timeline
- [x] best-effort ∧-elimination
  - [x] transform `|.| ∧ P` -> `|.| * P`
  - [x] transform `x1 ~ mu1 ∧ x2 ~ mu2` -> `(x1, x2) ~ mu12` with the right constraints on `mu12`
    - [x] add and existential quantifier around the new distribution
  - [x] top-level ∧ on the rhs becomes two goals (rule)
- [ ] some rules to actually do stuff
  - [x] top-level ∧ on the rhs becomes two goals (rule)
  - [x] remove existential quantifiers in the premise
    - [x] move universal constraints to the premise
  - [ ] split *-conjuncts on (program) variables
  - [ ] TODO encode `eta(v) != 0` => `P(v) |- Q(v)` (al momento lo dimostra per tutti i `v` e basta)
- [ ] evars
- [ ] frame inference

# TODO list
- support for `conditioning`
  - better syntax (allow `P` to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go and support unknown distributions)
- tests:
  - `Solver.Properties.is_precise`
- `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- `precise_assertions.make_precise_assertion`: TODO check if mu is finite support

- TODO: split pair equalities (?)

- extend types: bounded integers
  - TODO: support in ast and parser
  - TODO: support in SMT and make leaf prob_space (is there anything to do?)
  - TODO: typecheck of expr in assertions (after support in ast)

- complex distributions
  - more primitive distributions
  - define the language
  - typechecking

- remove constraints from universal quantifiers and encode them as pure facts in the premise (?)
