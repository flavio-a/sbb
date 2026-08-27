(lang dune 3.20)

(name probi)

(generate_opam_files true)

(source
 (github flavio-a/probi))

(authors "Flavio Ascari <flavio.ascari@uni-konstanz.de>")

(maintainers "Flavio Ascari <flavio.ascari@uni-konstanz.de>")

(license MIT)

; (documentation https://url/to/documentation)

(package
 (name probi)
 (synopsis "A short synopsis")
 (description "A longer description")
 (depends
  ocaml
  menhir
  (z3
   (>= 4.16))
  (smtml
   (>= 0.28))
  base
  ppx_expect
  ppx_deriving
  sexplib
  ppx_let
  cmdliner
  mtime)
 (tags
  ("add topics" "to describe" your project)))

(using menhir 3.0)

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/reference/dune-project/index.html
