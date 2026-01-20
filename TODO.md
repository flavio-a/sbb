# TODO list
- support for `conditioning`
  - better syntax (allow P to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go)
- support for `pure`
  - "existential" variables (eg. `∃ v . P` then `v` is existentially quantified in `P`)
  - "constant" variables (eg. `C v <- mu . P` then `v` is a constant in `P`)
    - handle via substitution
- performances:
  - measure and use generators for `Precise_assertions.Atoms_utils.all_atoms_of`?
