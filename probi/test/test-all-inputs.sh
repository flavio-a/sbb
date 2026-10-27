#! /usr/bin/bash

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
