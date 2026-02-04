#! /usr/bin/bash

for file in test-inputs/*; do
    echo "======================== $file ============================"
    echo ""
    time dune exec probi -- "$file"
    echo ""
done
