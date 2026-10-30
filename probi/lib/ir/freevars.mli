type var_set = Base.Set.M(Base.String).t
(** Sets of variables *)

val empty : var_set
val singleton : string -> var_set
val of_list : string list -> var_set
val mem : var_set -> string -> bool
val add : var_set -> string -> var_set
val union : var_set -> var_set -> var_set
val union_list : var_set list -> var_set
val remove : var_set -> string -> var_set
val inter : var_set -> var_set -> var_set
val is_empty : var_set -> bool

val fresh_name : ?prefix:string -> var_set -> string
(** Get a name fresh wrt to the given set of identifiers.

    Returns [prefix] itself when it is already fresh, and only otherwise draws
    from a global counter. Callers that need a name distinct from [prefix] must
    put [prefix] in the set. *)

val fv_identifier : Types.annotated_identifier -> var_set
(** Free variables of an identifier occurrence: the identifier itself plus the
    size variables its type mentions (so [x : Int[n]] has fv [{x, n}]). *)

val fv_int_bound : Types.int_bound -> var_set
(** The size variable named by a bound, if any. *)
