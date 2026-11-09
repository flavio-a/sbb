# scripts

## `benchmark.py`

Times the solver on `test-inputs/` and writes a CSV. Each run is a fresh process of `main` (or of
`solve_precise`, with `--exe solve_precise`). Needs only Python 3 (standard library) and `dune`.

```sh
scripts/benchmark.py -o bench.csv                 # whole corpus, 1 warm-up + 5 measured runs each
scripts/benchmark.py -n 10 --warmup 2 ot-unif     # only some inputs, more runs
scripts/benchmark.py --raw-output runs.csv        # also one row per run
scripts/benchmark.py --exe solve_precise          # time solve_precise instead of main
scripts/benchmark.py -- --push-forward=inline     # anything after `--` is passed to the executable
```

The summary CSV has one row per input:

- `result`: `error` / `timeout`, or the result line of the executable. For `main` that is `Solved` /
  `Unsolvable: <reason>`; for `solve_precise` it is `Entailment true` / `Entailment false` /
  `Unknown` / `Not precise: P` / `Not precise: Q`. If the runs disagree, all distinct results are
  listed, separated by `|`.
- `solver_*_s`: the time the executable reports for the proof search (mean, stddev, min, median,
  max). It is printed to the millisecond.
- `wall_mean_s`: the whole process, including parsing and Z3 start-up.

## `count-smt-uses.py`

Runs `main` on `test-inputs/` (or on the given inputs) and prints, for each input, how many times
"Solved with SMT" appears in the step log. Inputs with a count of 0 print nothing; if no input
prints anything, a single line says the SMT encoding was not used.

```sh
scripts/count-smt-uses.py                    # whole corpus
scripts/count-smt-uses.py ot-unif pir-unif   # only some inputs
```

## `bench_scale_out.py`

Benchmarks `test-inputs/otp-unary-scale-out` at a chosen width (the corpus file has 5 bits). It
generates the input with w bits in a temporary directory and benchmarks it with the code of
`benchmark.py`, so the output is the same CSV, one row per width (`otp-unary-scale-out-<w>`). It
takes the same options as `benchmark.py` (including `--exe`).

```sh
scripts/bench_scale_out.py 8                       # width 8
scripts/bench_scale_out.py --sweep 10              # widths 1..10 in one CSV
scripts/bench_scale_out.py --sweep 10 --from 4 -o scale.csv
scripts/bench_scale_out.py 8 -n 10 --warmup 2      # runs / warm-ups / --timeout / --raw-output
scripts/bench_scale_out.py --sweep 4 --exe solve_precise   # time solve_precise instead of main
scripts/bench_scale_out.py 8 -- --push-forward=inline   # anything after `--` is passed to the executable
```
