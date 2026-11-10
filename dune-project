(lang dune 3.20)

(name sbb)

(generate_opam_files true)

(source
 (github anonymous/probi))

(authors "anonymous")

(maintainers "anonymous")

(license MIT)

; (documentation https://url/to/documentation)

(package
 (name sbb)
 (synopsis "A short synopsis")
 (description "A longer description")
 (depends
  ocaml
  (menhir
   (>= 20180523))
  (z3
   (>= 4.15))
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
