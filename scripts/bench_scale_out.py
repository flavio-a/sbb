#!/usr/bin/env python3
"""Benchmark the solver on otp-unary-scale-out at a chosen width.

`test-inputs/otp-unary-scale-out` has 5 independent one-time-pad bits. This
script generates the same goal with w bits and hands it to benchmark.py's
run_benchmark, which does the timing; the CSV is benchmark.py's, with one row
per width (inputs are named otp-unary-scale-out-<w>).

  scripts/bench_scale_out.py 8                  # width 8 only
  scripts/bench_scale_out.py --sweep 10         # widths 1..10, one CSV
  scripts/bench_scale_out.py --sweep 10 --from 4 -o scale.csv
  scripts/bench_scale_out.py 8 -n 10 --warmup 2 # benchmark.py options
  scripts/bench_scale_out.py --sweep 4 --exe solve_precise
  scripts/bench_scale_out.py 8 -- --push-forward=inline  # flags for the executable

Generated files live in a temporary directory and are removed afterwards.
"""

import argparse
import sys
import tempfile
from pathlib import Path

import benchmark  # same directory; it is on sys.path when run as a script

BASE_NAME = "otp-unary-scale-out"


def generate(w: int) -> str:
    """The input of test-inputs/otp-unary-scale-out, with w bits instead of 5."""
    decls = "".join(
        f"k{i} : Bool\nm{i} : Bool\nc{i} : Bool\n" for i in range(1, w + 1)
    )
    premise = "\n* ".join(
        f"(k{i} ~ flip) * (m{i} ~ Ber(p)) * |c{i} = k{i} ^ m{i}|"
        for i in range(1, w + 1)
    )
    goal = "\n* ".join(f"(m{i} ~ Ber(p)) * (c{i} ~ flip)" for i in range(1, w + 1))
    return (
        f"// {w} independent one time pads\n"
        "p : Real @prob\n"
        f"{decls}"
        "%\n"
        "flip := Ber(f0.5)\n"
        "%\n"
        "\n"
        "%\n"
        "\n"
        f"  {premise}\n"
        "|-\n"
        f"  {goal}\n"
    )


def parse_args() -> tuple[argparse.Namespace, list[str]]:
    own_argv, exe_argv = benchmark.split_passthrough(sys.argv[1:])
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("w", type=int, help="number of bits (with --sweep: the maximum)")
    parser.add_argument(
        "--sweep",
        action="store_true",
        help="benchmark every width from --from up to w, not just w",
    )
    parser.add_argument(
        "--from",
        dest="first",
        type=int,
        default=1,
        help="smallest width of a sweep (default: 1)",
    )
    benchmark.add_run_options(parser)
    return parser.parse_args(own_argv), exe_argv


def main() -> None:
    args, exe_argv = parse_args()
    first = args.first if args.sweep else args.w
    if first < 1 or args.w < first:
        sys.exit(f"need 1 <= from <= w, got from={first}, w={args.w}")

    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for w in range(first, args.w + 1):
            path = Path(tmp) / f"{BASE_NAME}-{w}"
            path.write_text(generate(w))
            paths.append(path)
        benchmark.run_benchmark(paths, args, exe_argv)


if __name__ == "__main__":
    main()
