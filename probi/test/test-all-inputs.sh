#! /usr/bin/bash

for file in test-inputs/*; do
    echo "======================== $file ============================"
    echo ""
    # if [[ $file == "test-inputs/ot-unif" || $file == "test-inputs/ot-indep" ]]; then
    if [[ ! true ]]; then
        echo "skipped"
    else
        time dune exec main -- --print-steps=false "$file"
    fi
    echo ""
done
