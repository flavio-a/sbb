# scripts

## `benchmark.py`

Times the solver on `test-inputs/` and writes a CSV. Each run is a fresh `main` process. Needs only
Python 3 (standard library) and `dune`.

```sh
scripts/benchmark.py -o bench.csv                 # whole corpus, 1 warm-up + 5 measured runs each
scripts/benchmark.py -n 10 --warmup 2 ot-unif     # only some inputs, more runs
scripts/benchmark.py --raw-output runs.csv        # also one row per run
scripts/benchmark.py -- --push-forward=inline     # anything after `--` is passed to `main`
```

The summary CSV has one row per input:

- `result`: `Solved` / `Unsolvable: <reason>` / `error` / `timeout`. If the runs disagree, all
  distinct results are listed, separated by `|`.
- `solver_*_s`: the time `main` reports for the proof search (mean, stddev, min, median, max). It is
  printed to the millisecond.
- `wall_mean_s`: the whole process, including parsing and Z3 start-up.
