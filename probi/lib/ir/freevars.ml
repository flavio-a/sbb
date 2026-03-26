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

(** Get a name fresh wrt to the given set of identifiers. *)
let fresh_name ?(prefix : string = "fresh") (varset : var_set) : identifier =
  let prefix, n =
    match String.rsplit2 prefix ~on:'@' with
    | None -> (prefix, 0)
    | Some (start, finish) -> (
        try (start, Int.of_string finish + 1) with _ -> (prefix, 0))
  in
  let rec get_new (n : int) : string =
    let fresh = prefix ^ "@" ^ Int.to_string n in
    if Set.mem varset fresh then get_new (n + 1) else fresh
  in
  get_new n
