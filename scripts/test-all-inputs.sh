#! /usr/bin/bash

usage() {
    cat <<'EOF'
Usage: scripts/test-all-inputs.sh [MAIN_ARGS...]

Run the solver (`dune exec main`) on every regular file in test-inputs/
printing a header before each result. Subdirectories of test-inputs/ are
skipped. Run from the repository root.

Step-by-step logging is disabled (--print-steps=false). Any arguments are
passed on to main for every input, e.g. to change timeouts; run
`dune exec main -- --help` for the list.

Options:
  -h, --help   Show this help and exit.
EOF
}

for arg in "$@"; do
    if [[ $arg == "-h" || $arg == "--help" ]]; then
        usage
        exit 0
    fi
done

# Force a fixed collation order for the glob below, independent of the
# invoking shell's locale (otherwise e.g. "ot-unif" vs "otp-*" sorts
# differently between an interactive shell and a script run non-interactively).
export LC_ALL=C

first=true
for file in test-inputs/*; do
    # Subdirectories (e.g. temp/, or inputs parked for later) are not part of
    # the corpus.
    if [[ -f $file ]]; then
        if [[ $first == true ]]; then
            first=false
        else
            echo ""
        fi
        echo "======================== $file ============================"
        echo ""
        # if [[ $file == "test-inputs/ot-unif" || $file == "test-inputs/ot-indep" ]]; then
        if [[ ! true ]]; then
            echo "skipped"
        else
            dune exec main -- --print-steps=false "$@" "$file"
        fi
    fi
done
