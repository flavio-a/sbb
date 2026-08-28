#! /usr/bin/bash

for file in test-inputs/*; do
    if [[ ! $file == "test-inputs/temp" ]]; then
        echo "======================== $file ============================"
        echo ""
        # if [[ $file == "test-inputs/ot-unif" || $file == "test-inputs/ot-indep" ]]; then
        if [[ ! true ]]; then
            echo "skipped"
        else
            dune exec main -- --print-steps=false --invert-functions-timeout=2000 "$file"
        fi
        echo ""
    fi
done
