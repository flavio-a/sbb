# idk project name here

We need a quirky project name

## Setup
### Devcontainer
Everything is set up to work inside a devcontainer. After building the devcontainer, open a terminal in the root of the
project and run
```sh
./.devcontainer/install.sh
```
This installs the ocaml libraries and it should prompt you to install some system-wide packages needed by z3.

### Docker
Build with the provided `Dockerfile`:
```sh
docker build .
```

Then you can enter the container and play around. `probi` is installed as a shell command, and you can use `dune` to build stuff and play around with tests.

### Local execution

`dune` is the build system. Run from the root of the project, not inside `probi`.

Run build in watch mode (rebuild files on change)

```sh
dune build -w
```

Run the solver on a test input

```sh
dune exec main -- test-inputs/otp-unary
```

Run tests

```sh
dune runtest
```

Run the main executable on all test inputs and store results (check diff with git)

```sh
probi/test/test-all-inputs.sh &> probi/test/test-all-inputs-output.txt
```
