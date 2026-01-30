# TODO list
- put everything in a single SMT query for `get_inclusion_map` (what about `check_independency`?)
  - add a field to the pspace that encodes independency
  - encode `P1 <= P2` as
    "forall u_vars . (not indep(P1) /\ not indep(P2)) \/ (indep(P1) /\ indep(P2) /\ inclusion_map /\ probabilities match)"
- support for `conditioning`
  - better syntax (allow `P` to depend on `v`)
  - try to handle condition variable universally first, substitution as a fallback (if you can handle universally, you can do all cases in one go and support unknown distributions)
- tests:
  - `Solver.Properties.is_precise`
- performances:
  - measure and use generators for `Precise_assertions.Atoms_utils.all_atoms_of`?
