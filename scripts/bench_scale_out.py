#!/usr/bin/env python3
"""Benchmark the solver on otp-unary-scale-out at a chosen width.

`test-inputs/otp-unary-scale-out` has 5 independent one-time-pad bits. This
script generates the same goal with n bits and hands it to benchmark.py, which
does the timing; the CSV is benchmark.py's, with one row per width (inputs are
named otp-unary-scale-out-<n>).

  scripts/bench_scale_out.py 8                  # width 8 only
  scripts/bench_scale_out.py --sweep 10         # widths 1..10, one CSV
  scripts/bench_scale_out.py --sweep 10 --from 4 -o scale.csv
  scripts/bench_scale_out.py 8 -r 10 --warmup 2 # benchmark.py options
  scripts/bench_scale_out.py 8 -- --push-forward=inline  # flags for `main`

Generated files live in a temporary directory and are removed afterwards.
"""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

BENCHMARK = Path(__file__).resolve().parent / "benchmark.py"
BASE_NAME = "otp-unary-scale-out"


def generate(n: int) -> str:
    """The input of test-inputs/otp-unary-scale-out, with n bits instead of 5."""
    decls = "".join(
        f"k{i} : Bool\nm{i} : Bool\nc{i} : Bool\n" for i in range(1, n + 1)
    )
    premise = "\n* ".join(
        f"(k{i} ~ flip) * (m{i} ~ Ber(p)) * |c{i} = k{i} ^ m{i}|"
        for i in range(1, n + 1)
    )
    goal = "\n* ".join(f"(m{i} ~ Ber(p)) * (c{i} ~ flip)" for i in range(1, n + 1))
    return (
        f"// {n} independent one time pads\n"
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
    """Splits argv at `--`: what comes after goes to `main` (via benchmark.py)."""
    argv = sys.argv[1:]
    if "--" in argv:
        split = argv.index("--")
        own_argv, main_argv = argv[:split], argv[split + 1 :]
    else:
        own_argv, main_argv = argv, []

    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("n", type=int, help="number of bits (with --sweep: the maximum)")
    parser.add_argument(
        "--sweep",
        action="store_true",
        help="benchmark every width from --from up to n, not just n",
    )
    parser.add_argument(
        "--from",
        dest="first",
        type=int,
        default=1,
        help="smallest width of a sweep (default: 1)",
    )
    parser.add_argument(
        "-r", "--runs", type=int, help="measured runs per width (benchmark.py -n)"
    )
    parser.add_argument("--warmup", type=int, help="unmeasured runs per width")
    parser.add_argument("--timeout", type=float, help="wall-clock limit per run, in s")
    parser.add_argument("-o", "--output", help="summary CSV (default: stdout)")
    parser.add_argument("--raw-output", help="also write a CSV with one row per run")
    return parser.parse_args(own_argv), main_argv


def main() -> None:
    args, main_argv = parse_args()
    first = args.first if args.sweep else args.n
    if first < 1 or args.n < first:
        sys.exit(f"need 1 <= from <= n, got from={first}, n={args.n}")
    widths = range(first, args.n + 1)

    cmd = [sys.executable, str(BENCHMARK)]
    for flag, value in [
        ("-n", args.runs),
        ("--warmup", args.warmup),
        ("--timeout", args.timeout),
        ("-o", args.output),
        ("--raw-output", args.raw_output),
    ]:
        if value is not None:
            cmd += [flag, str(value)]

    with tempfile.TemporaryDirectory() as tmp:
        for n in widths:
            path = Path(tmp) / f"{BASE_NAME}-{n}"
            path.write_text(generate(n))
            cmd.append(str(path))
        if main_argv:
            cmd += ["--", *main_argv]
        sys.exit(subprocess.run(cmd).returncode)


if __name__ == "__main__":
    main()
