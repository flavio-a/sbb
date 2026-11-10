(** Builders for the IR values tests are made of.

    Tests construct {!Ir.Expr.typed_expr} and {!Ir.Distribution.distribution}
    values by hand, without going through the parser, so that they exercise one
    function on exactly the shape it sees in a real proof goal. Written out as
    records those shapes are mostly punctuation, which is why every test
    directory had grown its own copy of the same half-dozen constructors.

    The expression builders are generic in the distribution slot of
    {!Ir.Expr_gen.typed_expr}, so the same ones serve both instantiations: the
    [typed_expr] the solver uses, and the [pure_expr] a [Bind] body is made of.

    Two variants of each type-carrying builder are offered: one that computes
    the result type from the operands, and an [_at] one that takes the type
    literally. Tests need both -- an annotation that inference would not produce
    is sometimes exactly what is under test (a body whose declared width has
    drifted from its operands', say). *)

open Ir.Types
open Ir.Expr_gen
open Ir.Distribution

(** {1 Identifiers} *)

val ident :
  ?idx:int ->
  ?qualifier:var_qualifier ->
  string ->
  basic_var_type ->
  annotated_identifier
(** A variable of basic type. Defaults to a program variable with no world
    index. *)

val size_ident : string -> annotated_identifier
(** A size variable: an [Int] qualified [VarSize]. *)

val dist_ident :
  ?qualifier:var_qualifier -> string -> basic_var_type -> annotated_identifier
(** A variable of distribution type, over the given output type. Defaults to
    [VarUniversal]. *)

(** {1 Expressions} *)

val id_e : annotated_identifier -> 'd typed_expr
(** An occurrence of an already-built identifier. Raises if it is of
    distribution type. *)

val var_e :
  ?idx:int ->
  ?qualifier:var_qualifier ->
  string ->
  basic_var_type ->
  'd typed_expr
(** {!ident} and {!id_e} in one step: an occurrence of a variable named and
    typed as given. *)

val bind_var : string -> basic_var_type -> 'd typed_expr
(** An occurrence of the variable bound by a [Distribution.Bind], ie. [var_e] at
    [VarBind]. Every test that builds a push-forward body needs one. *)

val int_e : ?tau:basic_var_type -> int -> 'd typed_expr
(** An integer literal, of type [TInteger] unless [tau] says otherwise. *)

val int_lit : int -> 'd typed_expr
(** An integer literal annotated at its own tightest bound, [TIntegerBounded n].
    This is what the type checker infers for a literal, and what the [Bind] and
    push-forward tests write. *)

val bool_e : bool -> 'd typed_expr
val real_e : float -> 'd typed_expr

val unop : expr_un_op -> 'd typed_expr -> 'd typed_expr
(** Result type computed from the operand. Raises if the operator does not
    apply. *)

val unop_at : expr_un_op -> basic_var_type -> 'd typed_expr -> 'd typed_expr
(** Result type as given, whether or not inference agrees. *)

val binop : expr_bin_op -> 'd typed_expr -> 'd typed_expr -> 'd typed_expr
(** Result type computed from the operands. Raises if the operator does not
    apply. *)

val binop_at :
  expr_bin_op ->
  basic_var_type ->
  'd typed_expr ->
  'd typed_expr ->
  'd typed_expr
(** Result type as given, whether or not inference agrees. *)

val ternary :
  basic_var_type ->
  'd typed_expr ->
  'd typed_expr ->
  'd typed_expr ->
  'd typed_expr
(** [ternary tau guard then_ else_] *)

val pair : 'd typed_expr -> 'd typed_expr -> 'd typed_expr
(** [(a, b)], typed [TPair] of the two components' types. *)

val fst_e : 'd typed_expr -> 'd typed_expr
(** [fst e]. Raises unless [e] is pair-typed. *)

val snd_e : 'd typed_expr -> 'd typed_expr
(** [snd e]. Raises unless [e] is pair-typed. *)

(** {1 Distributions} *)

val dist_var :
  ?qualifier:var_qualifier -> string -> basic_var_type -> distribution
(** A distribution variable over the given output type. Defaults to
    [VarUniversal]; pass [~qualifier:VarExistential] for the evars a goal
    carries. *)

val bind_exn : string -> distribution -> pure_expr -> distribution
(** {!Ir.Distribution.mk_bind}, raising on the checks it makes. For tests that
    build a well-formed push-forward; the ones that are about those checks call
    [mk_bind] directly. *)
