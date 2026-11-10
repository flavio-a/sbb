(** The Z3 context the tests in this directory share.

    One per directory rather than one per test file: a context is expensive to
    build and nothing here depends on starting from a fresh one. *)

let ctx = Z3.mk_context []
