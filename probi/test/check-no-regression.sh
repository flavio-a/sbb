#! /usr/bin/bash

# Runs the full test-inputs corpus (via test-all-inputs.sh) and checks that
# what gets solved, and the failure reason for what doesn't, is unchanged
# from the checked-in baseline (test-all-inputs-output.txt) -- ignoring
# "Time taken by the solver: ..." lines, which vary run to run.
#
# Run from the repository root:
#   probi/test/check-no-regression.sh
#
# Exits 0 and prints nothing but a success message if there is no regression.
# Exits 1 and prints a diff (goal text, "Solved"/"Unsolvable: <reason>" lines)
# if the set of results changed.

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
cd "$repo_root"

baseline="probi/test/test-all-inputs-output.txt"
new_output="$(mktemp)"
trap 'rm -f "$new_output"' EXIT

probi/test/test-all-inputs.sh &> "$new_output"

strip_time() {
    grep -v '^Time taken by the solver:'
}

if diff -u <(strip_time <"$baseline") <(strip_time <"$new_output") >/tmp/probi-no-regression.diff; then
    echo "OK: no change in solved/failure-reason results (timing differences ignored)."
    rm -f /tmp/probi-no-regression.diff
    exit 0
else
    echo "REGRESSION: solved/failure-reason results changed (timing differences ignored):"
    echo ""
    cat /tmp/probi-no-regression.diff
    rm -f /tmp/probi-no-regression.diff
    exit 1
fi
