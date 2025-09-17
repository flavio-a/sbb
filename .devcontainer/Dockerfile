FROM docker.io/ocaml/opam:debian-12-ocaml-5.3

# Install libs
RUN opam init --reinit -ni
RUN opam update
RUN opam install dune ppx_deriving odoc ppx_inline_test menhirLib sexplib menhir

WORKDIR /home/opam/probia

CMD ["bash"]