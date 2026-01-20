# TODO list
- support for `conditioning`
  - better syntax (allow P to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go)
- support for `pure`
  - "existential" variables (eg. `∃ v . P` then `v` is existentially quantified in `P`)
- performances:
  - measure and use generators for `Precise_assertions.Atoms_utils.all_atoms_of`?
