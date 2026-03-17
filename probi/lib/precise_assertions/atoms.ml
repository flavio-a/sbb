(** Utility functions for atoms *)

open Ir.Program_states
open Ir.Distribution
open Base

(** We represent atoms as either the special value Null (the only atom of
    probability 0), an index or a compound of other atoms. *)
type atom =
  | AtNull
  | AtBase of int
  | AtPair of value * atom
  | AtList of atom list
[@@deriving show { with_path = false }, eq, ord, sexp]

(* An atoms_set describes how a valid atom looks like *)
type atoms_set =
  (* A valid atom for (FiniteS n) is (Base j) for 0 <= j < n *)
  | ASFinite of int
  | ASPair of finite_distribution_support * (value, atoms_set) List.Assoc.t
  | ASList of atoms_set list

let invalid_atom = Invalid_argument "Invalid atom shape"

module AtomHelpers = struct
  type t = atom

  let equal = equal_atom
  let compare = compare_atom
  let sexp_of_t = sexp_of_atom
  let hash = Hashtbl.hash
end

let rec all_atoms_of (atoms_set : atoms_set) : atom list =
  match atoms_set with
  | ASFinite n -> List.init n ~f:(fun i -> AtBase i)
  | ASPair (ds, as2) ->
      List.bind (all_support ds) ~f:(fun v ->
          List.Assoc.find_exn as2 v ~equal:equal_value
          |> all_atoms_of
          |> List.map ~f:(fun at -> AtPair (v, at)))
  | ASList [] -> [ AtList [] ]
  | ASList (atoms1 :: atoms_set') ->
      List.concat_map (all_atoms_of atoms1) ~f:(fun at ->
          List.map (all_atoms_of (ASList atoms_set')) ~f:(fun at' ->
              match at' with
              | AtList at'' -> AtList (at :: at'')
              | _ -> raise (Match_failure ("Doesn't happen", 31, 15))))

(** The number of atoms in a given atoms_set.

    It is guaranteed that [num_atoms set = List.length (all_atoms_of set)]. *)
let rec num_atoms (atoms_set : atoms_set) : int =
  match atoms_set with
  | ASFinite n -> n
  | ASPair (ds, as2) ->
      List.sum
        (module Int)
        (all_support ds)
        ~f:(fun v -> List.Assoc.find_exn as2 v ~equal:equal_value |> num_atoms)
  | ASList atoms ->
      List.map atoms ~f:num_atoms |> List.fold ~init:1 ~f:Int.( * )

(** Matches an atom to be a singleton and returns f (). Raise if the atom is
    invalid *)
let match_atom_singleton (f : 'a) (at : atom) : 'a =
  if equal_atom at (AtBase 0) then f else raise invalid_atom

(** Matches an atom to be a boolean and apply f on the boolean it represents.
    Raise if the atom is invalid *)
let match_atom_bool (f : bool -> 'a) (at : atom) : 'a =
  match at with
  | AtBase 0 -> f false
  | AtBase 1 -> f true
  | _ -> raise invalid_atom

(** Matches an atom to be in a finite domain (from 0 to n-1) and apply f on the
    index of the atom. Raise if the atom is invalid *)
let match_atom_finite (n : int) (f : int -> 'a) (at : atom) : 'a =
  match at with
  | AtBase v -> if 0 <= v && v < n then f v else raise invalid_atom
  | _ -> raise invalid_atom

(** Matches an atom to be a list of atoms and apply f on the resulting list.
    Raise if the atom is invalid *)
let match_atom_list (len : int) (f : atom list -> 'a) (at : atom) : 'a =
  match at with
  | AtList ats -> if List.length ats <> len then raise invalid_atom else f ats
  | _ -> raise invalid_atom

(** Matches an atom to be a pair of value, atom and apply f on the resulting
    pair. Raise if the atom is invalid *)
let match_atom_pair (f : value -> atom -> 'a) (at : atom) : 'a =
  match at with AtPair (v, at) -> f v at | _ -> raise invalid_atom
