# SBB - Solver for Bluebell Bunches

SBB is an automatic solver for Bluebell entailments. This is the implementation accompanying the PDLI paper submission.

The project was previously named `probi`; that name should survive only in the GitHub repository URL.

The project was developed using the name "precise" instead of "ideal" for assertions with a unique minimum model. We will change it before publication.

## Setup
### Docker

Import the image with
```sh
docker load -i SBB-artifact.tar.xz
```
or re-build it with the provided `Dockerfile`:
```sh
docker build -t sbb-artifact .
```
On the original machine, it takes ~10 minutes to complete the build.

Once the image is available, enter the container with
```sh
docker run -it --rm sbb-artifact bash
```

In the container, `sbb` and `solve_precise` are installed as shell commands. `dune` is the build system and can be used to run tests.

### Smoke test

Inside the docker container, run
```sh
dune build
```
(this will print some warnings for parser conflicts, that is normal)

Then
```sh
dune runtest
```
should report no output, and
```sh
sbb test-inputs/otp
```
should output
```
k ~ Ber(0.50) * m ~ Ber(p) * |(c = (k ⊕ m))| * [((p ≤ 1.00) ∧ (0.00 ≤ p))]
 |-
m ~ Ber(p) * c ~ Ber(0.50)
>>>>>>>>>
Lambda:
  ∀ p : Real
Gamma:
  p ≤ 1.00
  0.00 ≤ p
P: k ~ Ber(0.50) * m ~ Ber(p)
Q: m ~ Ber(p) * (k ⊕ m) ~ Ber(0.50)
>>> Trying to solve with make_step_q
>>> make_step_q found something, recursion
>>>>>>>>>
Lambda:
  ∀ p : Real
  C vq <- Ber(p)
Gamma:
  p ≤ 1.00
  0.00 ≤ p
P: k ~ Ber(0.50)
Q: (k ⊕ vq) ~ Ber(0.50)
>>> Trying to solve with make_step_q
>>> Solved with make_step_q
Solved
Time taken by the solver: 0.007s
```

### Local execution

`dune` is the build system. Run from the root of the project, not inside `sbb/`.

Run build in watch mode (rebuild files on change)

```sh
dune build -w
```

Run the solver on a test input
```sh
dune exec sbb -- <filename>
```
or
```sh
sbb <filename>
```

Run the internal tests
```sh
dune runtest
```

Run the SMT encoding of ideal and finite entailments
```sh
solve_precise <filename>
```

Run the solver on all test inputs and store results (check diff with git)

```sh
scripts/test-all-inputs.sh &> sbb/test/test-all-inputs-output.txt
```

### Devcontainer
Everything is set up to work inside a devcontainer. After building the devcontainer, open a terminal in the root of the
project and run
```sh
./.devcontainer/install.sh
```
This installs the ocaml libraries and it should prompt to install some system-wide packages needed by z3.

## Paper correspondence

### Implementation and paper description

The syntax of assertions (Fig. 3) is described in directory [ir/](sbb/lib/ir), the main file being [assertions.mli](sbb/lib/ir/assertions.mli).

The SMT encoding of ideal assertions (§ 4) is in [pspace_ordering.ml](sbb/lib/precise_assertions/pspace_ordering.ml), with all the supporting files in directory [precise_assertions/](sbb/lib/precise_assertions).

The judgment manipulated by SBB (Def. 5.1, § 5) are type `goal` in [state_t.ml](sbb/lib/solver/state_t.ml).

The invertible rules (Fig. 4, § 5.1) are applied by [normalizing_steps.ml](sbb/lib/solver/normalizing_steps.ml) and are implemented in directory [steps_spec/](sbb/lib/solver/steps_spec).

The function `find_matching_distr` (§ 5.2) is in [distr_matching.ml](sbb/lib/solver/distr_matching/distr_matching.ml), and it is the main interface of the submodule [distr_matching/](sbb/lib/solver/distr_matching/).

The syntax-drive steps performed by the search (§ 5.3) are implemented by `make_step_q` and `make_step_q_inner` in [solve_steps.ml](sbb/lib/solver/solve_steps.ml).

The instantiation of universal quantifiers (§ 5.5) is performed by `instantiate_conditioning_var` in [solve_steps.ml](sbb/lib/solver/solve_steps.ml).

### Reproducing the results (§ 6)

More details on all of these commands in [scripts/README.md](scripts/README.md).

The numbers in Table 1 can be reproduced with the script [benchmark.py](scripts/benchmark.py), that runs every input file in [test-inputs](test-inputs/) 5 times.
On the original machine, it takes ~3 minutes to finish. Most of the time is spent on input `polyhash-unif`, moving it outside of `test-inputs` reduces the time to ~30 seconds.

The numbers for the graph in Figure 6 (SL solver and SMT) can be produced with the script [bench_scale_out.py](scripts/bench_scale_out.py). It runs benchmark.py on temporary files generated on-the-fly containing the `w` independent copies of the OTP.
To reproduce the Storm numbers in Figure 6, see the Storm directory outside of this project.

The number of times the SMT encoding was used for each benchmark can be counted with [count-smt-uses.py](scripts/count-smt-uses.py). It runs every benchmark and counts how many times the string "Solved with SMT" appears in the step log. Only shows inputs that used the SMT solver.
