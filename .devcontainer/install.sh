#!/usr/bin/zsh

pre-commit install
eval $(opam env)
opam install .
