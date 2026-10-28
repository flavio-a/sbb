#!/usr/bin/env python3
"""Benchmark the solver on the test-inputs corpus and write the timings as CSV.

Each input is solved several times, each time in a fresh process of the chosen
executable (`main` by default, `solve_precise` with --exe), so that no global
state (Z3 global params, fresh-name counters, Local_config) leaks from one run
into the next. Two times are recorded per run:

  - solver time: what the executable itself reports ("Time taken by the
    solver: Xs"), i.e. the proof search only, excluding parsing and Z3 context
    creation;
  - wall time: the whole process, measured from here.

The result line is recorded as well, so a change in what gets proved shows up
next to the change in time. For `main` it is "Solved" / "Unsolvable: <reason>";
for `solve_precise` it is "Entailment true" / "Entailment false" / "Unknown" /
"Not precise: P" / "Not precise: Q".

Run from anywhere (the repository root is found from the script's location):

  scripts/benchmark.py                          # whole corpus, CSV on stdout
  scripts/benchmark.py -n 10 -o bench.csv       # 10 runs per input
  scripts/benchmark.py otp-unary ot-unif        # only some inputs
  scripts/benchmark.py --exe solve_precise      # time solve_precise instead of main
  scripts/benchmark.py -- --push-forward=inline # extra flags for the executable
"""

import argparse
import csv
import re
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
INPUTS_DIR = REPO_ROOT / "test-inputs"


@dataclass
class Executable:
    path: Path
    # Matches the line of stdout holding the result of the run.
    result_re: re.Pattern


EXECUTABLES = {
    "main": Executable(
        REPO_ROOT / "_build/default/probi/bin/main.exe",
        re.compile(r"^(Solved|Unsolvable: .*)$", re.MULTILINE),
    ),
    "solve_precise": Executable(
        REPO_ROOT / "_build/default/probi/bin/solve_precise.exe",
        re.compile(
            r"^(Entailment true|Entailment false|Unknown|Not precise: [PQ])$",
            re.MULTILINE,
        ),
    ),
}

# Always passed to the executable: no step log (it is slow to print and we
# discard it), and the solver time printed, since we parse it.
FIXED_EXE_ARGS = ["--print-steps=false", "--time-solver=true"]

SOLVER_TIME_RE = re.compile(r"^Time taken by the solver: ([0-9.]+)s$", re.MULTILINE)

SUMMARY_COLUMNS = [
    "input",
    "result",
    "runs",
    "solver_mean_s",
    "solver_stddev_s",
    "solver_min_s",
    "solver_median_s",
    "solver_max_s",
    "wall_mean_s",
]
RAW_COLUMNS = ["input", "run", "result", "solver_s", "wall_s"]


@dataclass
class Run:
    result: str
    # None when the executable did not print it (crash or timeout).
    solver_s: float | None
    wall_s: float


def split_passthrough(argv: list[str]) -> tuple[list[str], list[str]]:
    """Splits argv at `--`: what comes before is ours, what comes after goes
    to the executable untouched."""
    if "--" in argv:
        split = argv.index("--")
        return argv[:split], argv[split + 1 :]
    return argv, []


def add_run_options(parser: argparse.ArgumentParser) -> None:
    """Adds the options that control how a benchmark is run."""
    parser.add_argument(
        "--exe",
        choices=list(EXECUTABLES),
        default="main",
        help="executable to benchmark (default: main)",
    )
    parser.add_argument(
        "-n", "--runs", type=int, default=5, help="measured runs per input (default: 5)"
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=1,
        help="unmeasured runs per input before the measured ones (default: 1)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="wall-clock limit per run, in seconds (default: 120)",
    )
    parser.add_argument(
        "-o", "--output", help="summary CSV, one row per input (default: stdout)"
    )
    parser.add_argument("--raw-output", help="also write a CSV with one row per run")


def parse_args() -> tuple[argparse.Namespace, list[str]]:
    own_argv, exe_argv = split_passthrough(sys.argv[1:])
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "inputs",
        nargs="*",
        help="inputs to benchmark, as names in test-inputs/ or paths "
        "(default: every file in test-inputs/)",
    )
    add_run_options(parser)
    return parser.parse_args(own_argv), exe_argv


def resolve_inputs(names: list[str]) -> list[Path]:
    if not names:
        # Sorted by code point, the same order as the LC_ALL=C glob in
        # probi/test/test-all-inputs.sh. Subdirectories are not in the corpus.
        return sorted(p for p in INPUTS_DIR.iterdir() if p.is_file())
    inputs = []
    for name in names:
        path = Path(name)
        if not path.is_file():
            path = INPUTS_DIR / name
        if not path.is_file():
            sys.exit(f"No such input: {name}")
        inputs.append(path)
    return inputs


def run_once(
    exe: Executable, input_path: Path, exe_argv: list[str], timeout: float
) -> Run:
    cmd = [str(exe.path), *FIXED_EXE_ARGS, *exe_argv, str(input_path)]
    start = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return Run("timeout", None, time.perf_counter() - start)
    wall_s = time.perf_counter() - start

    result_match = exe.result_re.search(proc.stdout)
    time_match = SOLVER_TIME_RE.search(proc.stdout)
    if proc.returncode != 0 or result_match is None or time_match is None:
        return Run("error", None, wall_s)
    return Run(result_match.group(1), float(time_match.group(1)), wall_s)


def summarize(input_name: str, runs: list[Run]) -> dict:
    # Distinct results in order of appearance; more than one means the result
    # is not stable across runs (e.g. with --z3-threads > 1).
    results = list(dict.fromkeys(r.result for r in runs))
    solver_times = [r.solver_s for r in runs if r.solver_s is not None]
    row = {
        "input": input_name,
        "result": "|".join(results),
        "runs": len(runs),
        "wall_mean_s": f"{statistics.mean(r.wall_s for r in runs):.4f}",
    }
    if solver_times:
        stddev = statistics.stdev(solver_times) if len(solver_times) > 1 else 0.0
        row.update(
            {
                "solver_mean_s": f"{statistics.mean(solver_times):.4f}",
                "solver_stddev_s": f"{stddev:.4f}",
                "solver_min_s": f"{min(solver_times):.4f}",
                "solver_median_s": f"{statistics.median(solver_times):.4f}",
                "solver_max_s": f"{max(solver_times):.4f}",
            }
        )
    return row


def run_benchmark(
    inputs: list[Path], args: argparse.Namespace, exe_argv: list[str]
) -> None:
    """Builds, benchmarks every input with the options of `add_run_options`
    (read from `args`), and writes the summary (and raw) CSVs."""
    if args.runs < 1:
        sys.exit("--runs must be at least 1")
    exe = EXECUTABLES[args.exe]

    print("Building...", file=sys.stderr)
    subprocess.run(["dune", "build"], cwd=REPO_ROOT, check=True)

    summary_rows = []
    raw_rows = []
    for i, input_path in enumerate(inputs, start=1):
        print(f"[{i}/{len(inputs)}] {input_path.name} ...", end=" ", flush=True, file=sys.stderr)
        for _ in range(args.warmup):
            run_once(exe, input_path, exe_argv, args.timeout)
        runs = [run_once(exe, input_path, exe_argv, args.timeout) for _ in range(args.runs)]

        row = summarize(input_path.name, runs)
        summary_rows.append(row)
        for run_idx, run in enumerate(runs, start=1):
            raw_rows.append(
                {
                    "input": input_path.name,
                    "run": run_idx,
                    "result": run.result,
                    "solver_s": "" if run.solver_s is None else f"{run.solver_s:.3f}",
                    "wall_s": f"{run.wall_s:.4f}",
                }
            )
        print(f"{row.get('solver_mean_s', '-')}s {row['result']}", file=sys.stderr)

    write_csv(args.output, SUMMARY_COLUMNS, summary_rows)
    if args.raw_output:
        write_csv(args.raw_output, RAW_COLUMNS, raw_rows)


def write_csv(path: str | None, columns: list[str], rows: list[dict]) -> None:
    if path is None:
        writer = csv.DictWriter(sys.stdout, fieldnames=columns)
        writer.writeheader()
        writer.writerows(rows)
        return
    with open(path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=columns)
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    args, exe_argv = parse_args()
    run_benchmark(resolve_inputs(args.inputs), args, exe_argv)


if __name__ == "__main__":
    main()
