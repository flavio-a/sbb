#!/usr/bin/env python3
"""Count how many times the SMT encoding closes a goal, on the test-inputs corpus.

Runs `main` on every file in test-inputs/ (or on the given inputs, as names in
test-inputs/ or paths, like benchmark.py) and counts the occurrences of
"Solved with SMT" in its output. That line is part of the step log, so the log
is left on. For each input with a nonzero count, prints "<input>: <count>"; the
others print nothing. If nothing is printed for any input, prints a single line
saying so.

  scripts/count-smt-uses.py                    # whole corpus
  scripts/count-smt-uses.py ot-unif pir-unif   # only some inputs
  scripts/count-smt-uses.py -- --push-forward=inline   # extra flags for main
"""

import argparse
import subprocess
import sys

from benchmark import EXECUTABLES, REPO_ROOT, resolve_inputs, split_passthrough

SMT_MARKER = "Solved with SMT"


def main() -> None:
    own_argv, exe_argv = split_passthrough(sys.argv[1:])
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "inputs",
        nargs="*",
        help="inputs to run, as names in test-inputs/ or paths "
        "(default: every file in test-inputs/)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="wall-clock limit per run, in seconds (default: 120)",
    )
    args = parser.parse_args(own_argv)

    exe = EXECUTABLES["main"]
    print("Building...", file=sys.stderr)
    subprocess.run(["dune", "build"], cwd=REPO_ROOT, check=True)

    printed_any = False
    for input_path in resolve_inputs(args.inputs):
        cmd = [str(exe.path), *exe_argv, str(input_path)]
        try:
            proc = subprocess.run(
                cmd, capture_output=True, text=True, timeout=args.timeout
            )
        except subprocess.TimeoutExpired:
            continue
        count = proc.stdout.count(SMT_MARKER)
        if count > 0:
            print(f"{input_path.name}: {count}")
            printed_any = True

    if not printed_any:
        print("The SMT encoding was not used for any of the input files")


if __name__ == "__main__":
    main()
