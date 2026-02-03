# TODO list
- support for `conditioning`
  - better syntax (allow `P` to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go and support unknown distributions)
- tests:
  - `Solver.Properties.is_precise`
- performances:
  - making (existential?) quantifiers is slow, define indicators and mu as let and not existential quantifiers in `Precise_assertions.pspace_ordering.le`
