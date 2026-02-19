# TODO list
- support for `conditioning`
  - better syntax (allow `P` to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go and support unknown distributions)
- tests:
  - `Solver.Properties.is_precise`
- `precise_assertions.make_precise_assertion`: TODO rename bound variables on conds to avoid captures
- `precise_assertions.make_precise_assertion`: TODO check if mu is finite support

- complex distributions
  - extend types: pairs
    - TODO: split pair equalities (?)
  - extend types: bounded integers
    - TODO: support in SMT and make leaf prob_space (is there anything to do?)
    - TODO: support in ast and parser
    - TODO: typecheck of expr in assertions (after support in ast)
  - more primitive distributions
  - define the language
  - typechecking
