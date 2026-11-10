(** Internal representation (IR) for assertions *)

open Types
open Program_states
open Expr
open Distribution
open Freevars
open Base

type assertion = {
  p : assertion_tree;
  and_star_simplified : bool;
  precise : bool;
}
(** Decorated assertions *)

and decorated_conditioning = { eta : distribution; v : string; p : assertion }
(** [C eta -> v . p]. The expressions partitioning it are not stored but read
    off [p] every time, see {!partition_exprs}. *)

and assertion_tree =
  | Pure of typed_expr
  | Sure of typed_expr
  | Dist of typed_expr * distribution
  | Relational of typed_expr
  | And of assertion list
  | Star of assertion list
  | Exist of string * var_type * assertion
  | Conditioning of decorated_conditioning
[@@deriving eq, show]

val assertion_of_assertion_tree :
  ?and_star_simplified:bool -> assertion_tree -> assertion

val aoat : ?and_star_simplified:bool -> assertion_tree -> assertion

val pure_true : assertion
(** [[true]] assertion *)

(* Deconstructors *)
val is_star : assertion -> assertion list option
val is_and : assertion -> assertion list option
val is_dist : assertion -> (typed_expr * distribution) option
val is_sure : assertion -> typed_expr option
val is_sure_pure : assertion -> typed_expr option
val is_conditioning : assertion -> decorated_conditioning option
val is_existential : assertion -> (string * var_type * assertion) option

val match_pure_sure : typed_expr -> assertion -> bool
(** [p == |e|] or [p == [e]] *)

val match_true : assertion -> bool
(** [p == |true|] or [p == [true]] *)

val bunched_assertions : assertion -> assertion list
(** Given an assertion, returns the list of assertions in the top level bunch,
    ie. in the biggest tree of *- and ∧-conjuncts *)

val sure_equalities : assertion -> (typed_expr * typed_expr) list
(** The equalities [a = b] among the [Sure] conjuncts of the top-level bunch of
    an assertion (see {!bunched_assertions}), each [Sure] split on its top-level
    ∧, as [(a, b)] in body order. *)

val partition_exprs : decorated_conditioning -> typed_expr list
(** The expressions [E] partitioning a conditioning [C eta -> v . p]: the
    aliases of [v] in [p], ie. every [E] such that [|E = v|] (either way round)
    is in {!sure_equalities} of [p].

    Plus the aliases of [v] that [p] only states component-wise: from
    [|fst v = a|] and [|snd v = b|], the pair [(a, b)]. This is what
    [simplify_expr] turns an equation between pairs into (a [c_unit_r] body
    [|v = (a, b)|] becomes [|fst v = a ∧ snd v = b|] on the spot), and it is
    what the goal-side matching needs to see as one expression. Reassembly is
    driven by the type of [v] and goes through nested pairs; at every level it
    takes the equations on that projection itself, then every pair made of an
    alias of each component.

    Direct aliases come first, in body order, then the reassembled ones, without
    duplicates. Computed from [p] every time, so nothing here goes stale when
    the body is rewritten (eg. an equation that only becomes [|q = v|] after an
    instantiation is simplified away). *)

val fv : assertion -> var_set
(** Set of free variables of an assertion *)

val rename_variable :
  identifier -> annotated_identifier -> assertion -> assertion
(** Renaming of variables in assertions. Every occurrence of the old variable
    becomes the given annotated identifier, so this also re-annotates a variable
    when the two names are the same. *)

val alpha_rename : identifier -> identifier -> assertion -> assertion
(** [alpha_rename x z] renames [x] to [z], keeping each occurrence's annotation.
    The identity when [x] and [z] are the same name. *)

val replace_var :
  annotated_identifier -> value -> assertion -> assertion Or_error.t
(** Replacement of variable with a value in assertions *)

val subst_var :
  annotated_identifier -> typed_expr -> assertion -> assertion Or_error.t
(** Substitution of variable with an expression in assertions *)

val replace_distr :
  annotated_identifier -> distribution -> assertion -> assertion Or_error.t
(** Replaces a distribution variable with a distribution in assertions *)
