type identifier = string [@@deriving eq, show, ord]

(** Bound [n] of [TIntegerBounded] / [Uniform]. [BVar] names a size variable (a
    universally quantified Int, declared later as [@size]); it is a plain
    identifier, not an expression, so types don't depend on expressions. *)
type int_bound = BConst of int | BVar of identifier [@@deriving eq, show]

type basic_var_type =
  | TBoolean
  | TIntegerBounded of int_bound
  | TInteger
  | TReal
  | TPair of basic_var_type * basic_var_type
[@@deriving eq, show]

type var_type = TBasic of basic_var_type | TDistribution of basic_var_type
[@@deriving eq, show]

(** Qualifier for variables.

    The declaration order matters: [compare_var_qualifier] drives
    [Expr_gen.le_identifiers_kind], which decides which side of an equality is
    the definiendum, later constructors being defined in terms of earlier ones.
    [VarBind] qualifies the variable bound by a [Distribution.Bind] -- local to
    that distribution's body, and never the left-hand side of a definitional
    equality -- so it sits at the least-definable end.

    [VarSize] qualifies a size variable: a universally quantified [Int], always
    [>= 1], that appears inside types ([Int[n]], [U(n)]) through [BVar]. The
    solver must never rename, substitute or define it, so it sits right after
    [VarBind], also at the least-definable end. *)
type var_qualifier =
  | VarBind
  | VarSize
  | VarConditioning
  | VarUniversal
  | VarProgram
  | VarExistential
[@@deriving eq, show, ord]

type annotated_var_type = { var_type : var_type; qualifier : var_qualifier }
[@@deriving eq, show]

type annotated_identifier = {
  id : identifier;
  idx : int option;
  tau : annotated_var_type;
}
[@@deriving eq, show]

type 'a definitions = (identifier, 'a) Base.List.Assoc.t [@@deriving eq, show]
type variables_environment = annotated_var_type definitions

val get_basic_type : var_type -> basic_var_type option
(** Gets the basic_var_type from a TBasic var_type, or None if the type is a
    distribution *)

val first_type : basic_var_type -> basic_var_type option
val second_type : basic_var_type -> basic_var_type option
val is_pair_type : basic_var_type -> (basic_var_type * basic_var_type) option

val get_distribution_output_type : var_type -> basic_var_type option
(** Gets the output type of a TDistribution, or None if the type is a basic type
*)

val get_identifier_idx : int option -> int
val is_program_vartype : annotated_var_type -> bool

val is_universal_variable : annotated_identifier -> bool
(** Whether this is a [VarUniversal] variable. [false] for [VarSize], even
    though a size is semantically a universal [Int]: callers that treat
    universals as free to sample, substitute or define must not touch sizes. *)

val is_size_variable : annotated_identifier -> bool
(** Whether this is a [VarSize] variable. *)

val size_vars_of_int_bound : int_bound -> identifier list
(** The size variable named by a bound, if any. *)

val size_vars_of_basic_type : basic_var_type -> identifier list
(** Size variables mentioned in a type (through [TPair] too), with repeats. *)

val size_vars_of_var_type : var_type -> identifier list
(** As {!size_vars_of_basic_type}, through [TDistribution]. *)

val is_existential_variable : annotated_identifier -> bool
val is_condition_variable : annotated_identifier -> bool

val is_bind_variable : annotated_identifier -> bool
(** Whether this is the variable bound by a [Distribution.Bind]. Such a variable
    is local to that distribution's body: it never appears in the solver's
    [lambda], nor in a [gamma] equality. *)

val is_program_variable : annotated_var_type definitions -> identifier -> bool

val le_annotated_identifier_notype :
  annotated_identifier -> annotated_identifier -> bool

val flatten_pair_types : basic_var_type -> basic_var_type list
(** Given a type, flattens it's pair structure in a list, preserving order *)

val pack_list_type : basic_var_type list -> basic_var_type
(** Packing of a list of types into a type using right-associated pairs. *)

val is_same_type : basic_var_type -> basic_var_type -> bool
(** Checks if two types describe the same type (ie. one can be used in place of
    another). For instance, TInteger and TIntegerBounded are the same type *)

val contains_type : basic_var_type -> basic_var_type -> bool
(** [contains_type outer inner] holds when every value of [inner] is a value of
    [outer]. Unlike {!is_same_type} this is directional: [Int[20]] contains
    [Int[10]] but not the other way round.

    Use it where a type has to *accommodate* values rather than merely be
    compatible with them. *)

val equal_annotated_identifier_upto_bounds :
  annotated_identifier -> annotated_identifier -> bool
(** Whether two occurrences denote the same variable, ignoring the width of an
    integer type.

    [annotated_identifier] derives structural equality, which makes an [Int[10]]
    occurrence and an [Int[20]] occurrence of one variable compare unequal.
    Identity still includes the world index and the qualifier: [c{1}] and [c{2}]
    are different variables, as are a program and a universal [x]. *)
