(** List of free variables in an assertion *)

open Types
open Base

type var_set = Set.M(String).t

let empty : var_set = Set.empty (module String)
let singleton : identifier -> var_set = Set.singleton (module String)
let of_list : string list -> var_set = Set.of_list (module String)
let mem : var_set -> identifier -> bool = Set.mem
let add : var_set -> identifier -> var_set = Set.add
let union : var_set -> var_set -> var_set = Set.union
let union_list : var_set list -> var_set = Set.union_list (module String)
let remove : var_set -> identifier -> var_set = Set.remove
let inter : var_set -> var_set -> var_set = Set.inter
let is_empty : var_set -> bool = Set.is_empty

(* Global counter for fresh names *)
let fresh_global_counter : int ref = ref 0
let is_digit (c : char) = match c with '0' .. '9' -> true | _ -> false

(** Get a name fresh wrt to the given set of identifiers.

    Returns [prefix] itself when it is already fresh. Only when it is taken does
    this draw from the global counter: a draw perturbs every fresh name
    generated afterwards, which invalidates caches and makes test output depend
    on execution order, so it is avoided whenever possible. Callers that need a
    name distinct from [prefix] must therefore put [prefix] in [varset]. *)
let fresh_name ?(prefix : string = "fresh") (varset : var_set) : identifier =
  if not (Set.mem varset prefix) then prefix
  else
    let prefix =
      match String.rsplit2 prefix ~on:'@' with
      | None -> prefix
      | Some (start, finish) ->
          if String.for_all ~f:is_digit finish then start else prefix
    in
    let rec get_new (() : unit) : string =
      let n = !fresh_global_counter in
      fresh_global_counter := n + 1;
      let fresh = prefix ^ "@" ^ Int.to_string n in
      if Set.mem varset fresh then get_new () else fresh
    in
    get_new ()

(** Free variables of an identifier occurrence: the identifier itself plus the
    size variables its type mentions. *)
let fv_identifier (x : annotated_identifier) : var_set =
  union (singleton x.id) (of_list (size_vars_of_var_type x.tau.var_type))

(** Free variables of an [int_bound]: the size variable it names, if any. *)
let fv_int_bound (b : int_bound) : var_set = of_list (size_vars_of_int_bound b)
