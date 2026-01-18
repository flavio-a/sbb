(** Utility functions for atoms *)

(* open Base.Sequence *)
(* open Generator *)
open Assertions.Program_states
open Prob_space_t

module AtomHelpers = struct
  type t = atom

  let equal = equal_atom
  let compare = compare_atom
  let sexp_of_t = sexp_of_atom
  let hash = Hashtbl.hash
end

open Base

let rec all_atoms_of (atoms_set : atoms_set) : atom list =
  match atoms_set with
  | FiniteS n -> List.init n ~f:(fun i -> Base i)
  | PairS (ds, as2) ->
      List.bind (Assertions.Utils.all_support ds) ~f:(fun v ->
          List.Assoc.find_exn as2 v ~equal:equal_value
          |> all_atoms_of
          |> List.map ~f:(fun at -> Pair (v, at)))
  | ListS [] -> [ List [] ]
  | ListS (atoms1 :: atoms_set') ->
      List.concat_map (all_atoms_of atoms1) ~f:(fun at ->
          List.map (all_atoms_of (ListS atoms_set')) ~f:(fun at' ->
              match at' with
              | List at'' -> List (at :: at'')
              | _ -> raise (Failure "Doesn't happen")))

(** Matches an atom to be a boolean and apply f on the boolean it represents.
    Raise if the atom is invalid *)
let match_atom_bool (f : bool -> 'a) (at : atom) : 'a =
  match at with Base 0 -> f false | Base 1 -> f true | _ -> raise invalid_atom

(** Matches an atom to be in a finite domain (from 0 to n-1) and apply f on the
    index of the atom. Raise if the atom is invalid *)
let match_atom_finite (n : int) (f : int -> 'a) (at : atom) : 'a =
  match at with
  | Base v -> if 0 <= v && v < n then f v else raise invalid_atom
  | _ -> raise invalid_atom

(** Matches an atom to be a list of atoms and apply f on the resulting list.
    Raise if the atom is invalid *)
let match_atom_list (f : atom list -> 'a) (at : atom) : 'a =
  match at with List ats -> f ats | _ -> raise invalid_atom

(** Matches an atom to be a pair of value, atom and apply f on the resulting
    pair. Raise if the atom is invalid *)
let match_atom_pair (f : value -> atom -> 'a) (at : atom) : 'a =
  match at with Pair (v, at) -> f v at | _ -> raise invalid_atom
