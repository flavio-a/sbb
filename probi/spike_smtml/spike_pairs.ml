(* Standalone spike (see probi/spike_smtml/dune): confirms the OCaml-level pair
   encoding and gensym helper that SMTML_MIGRATION_PLAN.md step 3 settled on
   after reading the installed smtml sources (no compound/datatype sort is
   usable against the Z3 backend, so a probi [TPair] can't be a single SMT
   term the way it was under [Z3.Datatype]). Not wired into any library; run
   manually with [dune exec probi/spike_smtml/spike_pairs.exe]. *)

open Smtml
module Z3Batch = Solver.Batch (Z3_mappings)

(* Mirrors [Ir.Types.basic_var_type]'s shape: a probi value is either one SMT
   term, or a pair of two (recursively) encoded values that never gets fused
   into a single SMT term. [First]/[Second] become plain OCaml projections;
   equality/[ite] on two [Pair]s recurse component-wise instead of relying on
   a datatype accessor/constructor. *)
type encoded_value = Scalar of Expr.t | Pair of encoded_value * encoded_value

let rec equal_encoded (a : encoded_value) (b : encoded_value) : Expr.t =
  match (a, b) with
  | Scalar a, Scalar b -> Expr.Bool.equal a b
  | Pair (a1, a2), Pair (b1, b2) ->
      Expr.Bool.and_ (equal_encoded a1 b1) (equal_encoded a2 b2)
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "equal_encoded: shape mismatch"

let rec ite_encoded (guard : Expr.t) (a : encoded_value) (b : encoded_value) :
    encoded_value =
  match (a, b) with
  | Scalar a, Scalar b -> Scalar (Expr.Bool.ite guard a b)
  | Pair (a1, a2), Pair (b1, b2) ->
      Pair (ite_encoded guard a1 a2, ite_encoded guard b1 b2)
  | Scalar _, Pair _ | Pair _, Scalar _ ->
      invalid_arg "ite_encoded: shape mismatch"

(* Gensym helper for invert_functions.ml's fresh function symbols: smtml has
   no [mk_fresh_func_decl] equivalent (confirmed in spike.ml already), so
   freshness has to come from a counter. This is the shape smt_utils.ml's
   real helper should take. *)
let fresh_symbol =
  let counter = ref 0 in
  fun (ty : Ty.t) (prefix : string) : Symbol.t ->
    incr counter;
    Symbol.make_const ty (Printf.sprintf "%s-%d" prefix !counter)

let () =
  (* Build two symbolic pairs (Int * Bool) and check that asserting them
     pairwise-equal actually constrains both components, the way a single
     Z3.Datatype-backed pair equality used to. *)
  let x1 = Expr.symbol (Symbol.make_const Ty.Ty_int "x1") in
  let x2 = Expr.symbol (Symbol.make_const Ty.Ty_bool "x2") in
  let y1 = Expr.symbol (Symbol.make_const Ty.Ty_int "y1") in
  let y2 = Expr.symbol (Symbol.make_const Ty.Ty_bool "y2") in
  let px = Pair (Scalar x1, Scalar x2) in
  let py = Pair (Scalar y1, Scalar y2) in
  let pair_eq = equal_encoded px py in
  (* Consistent assignment should be SAT. *)
  let solver = Z3Batch.create () in
  Z3Batch.add solver
    [ pair_eq; Expr.Bool.equal x1 (Expr.value (Value.Int (Z.of_int 3))) ];
  (match Z3Batch.check solver [] with
  | `Sat -> print_endline "pair equality (consistent): SAT (expected)"
  | `Unsat -> print_endline "pair equality (consistent): UNSAT (unexpected)"
  | `Unknown -> print_endline "pair equality (consistent): UNKNOWN (unexpected)");
  (* Forcing the components apart should be UNSAT: confirms equality really
     decomposed into both components, not just the first. *)
  let solver2 = Z3Batch.create () in
  Z3Batch.add solver2
    [
      pair_eq;
      Expr.Bool.equal x1 (Expr.value (Value.Int (Z.of_int 3)));
      Expr.Bool.equal y1 (Expr.value (Value.Int (Z.of_int 4)));
    ];
  (match Z3Batch.check solver2 [] with
  | `Unsat ->
      print_endline "pair equality (inconsistent x1/y1): UNSAT (expected)"
  | `Sat -> print_endline "pair equality (inconsistent x1/y1): SAT (unexpected)"
  | `Unknown ->
      print_endline "pair equality (inconsistent x1/y1): UNKNOWN (unexpected)");
  (* ite over two pairs, then project the first component and check it. *)
  let guard = Expr.Bool.equal x1 (Expr.value (Value.Int (Z.of_int 3))) in
  (match ite_encoded guard px py with
  | Pair (Scalar chosen_first, _) -> (
      let solver3 = Z3Batch.create () in
      Z3Batch.add solver3
        [
          guard;
          Expr.Bool.equal x1 (Expr.value (Value.Int (Z.of_int 3)));
          Expr.Bool.equal chosen_first (Expr.value (Value.Int (Z.of_int 99)));
        ];
      match Z3Batch.check solver3 [] with
      | `Unsat ->
          print_endline
            "ite over pairs picks the guarded branch: UNSAT (expected, since \
             guard picks x not y)"
      | `Sat ->
          print_endline
            "ite over pairs picks the guarded branch: SAT (unexpected)"
      | `Unknown ->
          print_endline
            "ite over pairs picks the guarded branch: UNKNOWN (unexpected)")
  | _ -> assert false);
  (* gensym: two calls with the same prefix must produce distinct symbols. *)
  let s1 = fresh_symbol Ty.Ty_int "f-inv" in
  let s2 = fresh_symbol Ty.Ty_int "f-inv" in
  Printf.printf "gensym: %s <> %s: %b (expected true)\n" (Symbol.to_string s1)
    (Symbol.to_string s2)
    (not (Symbol.equal s1 s2))
