# SBB - Solver for Bluebell Bunches

SBB is an automatic solver for Bluebell entailments. This is the implementation accompanying the PDLI paper submission. (The project was previously named `probi`; that name survives only in a few historical places, such as the GitHub repository URL.)

## Setup
### Devcontainer
Everything is set up to work inside a devcontainer. After building the devcontainer, open a terminal in the root of the
project and run
```sh
./.devcontainer/install.sh
```
This installs the ocaml libraries and it should prompt to install some system-wide packages needed by z3.

### Docker
Build with the provided `Dockerfile`:
```sh
docker build .
```

Then you can enter the container and play around. `sbb` is installed as a shell command, and you can use `dune` to build stuff and play around with tests.

### Local execution

`dune` is the build system. Run from the root of the project, not inside `sbb`.

Run build in watch mode (rebuild files on change)

```sh
dune build -w
```

Run the solver on a test input

```sh
dune exec sbb -- test-inputs/otp-unary
```

Run tests

```sh
dune runtest
```

Run the main executable on all test inputs and store results (check diff with git)

```sh
scripts/test-all-inputs.sh &> sbb/test/test-all-inputs-output.txt
```

## Paper correspondence

### Implementation and paper description

The syntax of assertions (Fig. 3) is described in directory [ir/](sbb/lib/ir), the main file being [assertions.mli](sbb/lib/ir/assertions.mli).

The SMT encoding of precise assertions (§ 4) is in [pspace_ordering.ml](sbb/lib/precise_assertions/pspace_ordering.ml), with all the supporting files in directory [precise_assertions/](sbb/lib/precise_assertions).

The invertible rules (Fig. 4) are applied by [normalizing_steps.ml](sbb/lib/solver/normalizing_steps.ml) and are implemented in directory [steps_spec/](sbb/lib/solver/steps_spec).

The distribution matching machinery (§ 5) lives in directory [distr_matching/](sbb/lib/solver/distr_matching/), with interface in [distr_matching.ml](sbb/lib/solver/distr_matching/distr_matching.ml).

The syntax-drive steps performed by the search (§ 5) are implemented by `make_step_q` (top-level assertion) and `make_step_q_inner` (assertion inside a *-cojunct) in [solve_steps.ml](sbb/lib/solver/solve_steps.ml).

The instantiation of quantifiers is performed by `instantiate_conditioning_var` in [solve_steps.ml](sbb/lib/solver/solve_steps.ml).

### Reproducing the results

The numbers in Table 1 can be reproduced with the script [benchmark.py](scripts/benchmark.py), that runs every input file in [test-inputs](test-inputs/) 5 times.

The numbers for the graph in Figure 6 (SL solver and SMT) can be produced with the script [bench_scale_out.py](scripts/bench_scale_out.py). It runs benchmark.py on temporary files generated on-the-fly containing the `w` copies of the OTP.
To reproduce the Storm numbers in Figure 6, see the Storm directory outside of this project.

The number of times the SMT encoding was used for each benchmark can be counted with [count-smt-uses.py](scripts/count-smt-uses.py). It runs every benchmark and counts how many times the string "Solved with SMT" appears in the step log. Only shows inputs that used the SMT solver.
