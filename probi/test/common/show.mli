(** Printers for expect tests.

    Every test here reports through stdout, and most of them print one of a
    handful of things: a boolean verdict, an expression, a distribution, or an
    [Or_error.t] whose error text is the point of the test. These are those
    printers, so that the same value prints the same way wherever it is checked.
*)

open Ir.Types
open Base

val line : string -> unit
(** [Stdlib.print_endline], named so a test does not have to spell out which
    [print_endline] it means under [open Base]. *)

val str : string -> unit
(** Prints without a trailing newline, for tests that put several verdicts on
    one line. *)

val bool : bool -> unit
val expr : Ir.Expr.typed_expr -> unit
val distribution : Ir.Distribution.distribution -> unit
val basic_var_type : basic_var_type -> unit

val support : Ir.Distribution.distribution -> unit
(** The support of a finite distribution as a comma-separated list of values, or
    the error explaining why it has none. *)

val fv : Ir.Freevars.var_set -> unit
(** A set of free variables, comma-separated in sorted order. *)

val option : ?none:string -> ('a -> string) -> 'a option -> unit
(** [None] prints as [none], "None" by default. *)

val or_error : ?prefix:string -> ok:('a -> string) -> 'a Or_error.t -> unit
(** An error prints as [prefix] followed by [Error.to_string_hum]. The default
    prefix is ["Error: "]; pass [~prefix:""] where the error text stands alone.
*)
