(** Reading an inclusion map between two probability spaces back out of a Z3
    model, for [test_inclusion_map.ml] to check. *)

open Smtencoding.Encode_program_states
open Precise_assertions.Atoms
open Precise_assertions.Prob_space_t
open Precise_assertions.Pspace_ordering
open Assertion_fixtures
open Base

(** Returns a map from atoms of P2 to atoms of P1 corresponding to inclusion,
    ignoring atoms with prob 0. If any atom of P2 with prob > 0 is not included
    in an atom of P1 with prob > 0, returns None.

    Internally, encodes everything as a single, big SMT query and retrieves the
    association a-posteriori. This allows better handling of non-trivially empty
    atoms. *)
let get_inclusion_map (ctx : Z3.context) (vars : Ir.Types.variables_environment)
    (p1 : prob_space) (p2 : prob_space) :
    (atom, atom option) List.Assoc.t option =
  let solver = Z3.Solver.mk_solver ctx None in
  let accessors, state_vars = make_vars_accessors ~prefix:"_u_st_" ctx vars in
  let inclusion_map = mk_smt_inclusion_map ctx accessors state_vars p1 p2 in
  Z3.Solver.add solver [ inclusion_map.encoding ];
  (* SMT solve *)
  match Z3.Solver.check solver [] with
  | Z3.Solver.UNSATISFIABLE -> None
  | Z3.Solver.UNKNOWN -> failwith "Too hard for the SMT"
  | Z3.Solver.SATISFIABLE ->
      let model = Option.value_exn (Z3.Solver.get_model solver) in
      (* Make the lists Atoms(P1) and Atoms(P2). *)
      let atoms_p1 = all_atoms_of p1.atoms in
      let atoms_p2 = all_atoms_of p2.atoms in
      let get_containing_atom
          ((i2, inds) : int * (int, Z3.Expr.expr) Base.List.Assoc.t) :
          atom * atom option =
        let at2 = List.nth_exn atoms_p2 i2 in
        (* Inspect the model, looking for an i_{.,at2} that is true *)
        let indicators_true =
          List.filter inds ~f:(fun (_, ind) ->
              Z3.Model.eval model ind false
              |> Option.filter ~f:(Z3.Expr.equal (Z3.Boolean.mk_true ctx))
              |> Option.is_some)
        in
        (* This was SAT, so either there is one containing atom or the
           probability is 0 *)
        match indicators_true with
        | [] -> (at2, None)
        | [ (i1, _) ] -> (at2, Some (List.nth_exn atoms_p1 i1))
        | _ ->
            failwith
              (Printf.sprintf "model with more than 1 containing atom for %s"
                 (show_atom at2))
      in
      inclusion_map.indicators |> List.map ~f:get_containing_atom |> fun at ->
      Some at

(** The inclusion map from the atoms of [q]'s probability space to [p]'s. *)
let inclusion_map_of p q =
  get_inclusion_map ctx vars (make_pspace p) (make_pspace q)
