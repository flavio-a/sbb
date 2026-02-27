#! /usr/bin/bash

for file in test-inputs/*; do
    echo "======================== $file ============================"
    echo ""
    time dune exec main -- "$file"
    echo ""
done
