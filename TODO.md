# TODO list
- support for `conditioning`
  - split by cases (?)
  - simplify the resulting sigma-algebra (?)
- support for `pure`
  - "existential" variables (eg. `∃ v . P` then `v` is existentially quantified in `P`)
  - "constant" variables (eg. `C v <- mu . P` then `v` is a constant in `P`)
    - handle via substitution
    - try to handle universally first, then via substitution? (if you can handle universally, you can do all cases in one go)
