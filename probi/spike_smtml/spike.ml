(* Standalone spike (see probi/spike_smtml/dune): exercises the smtml APIs
   invert_functions.ml's port will need before committing to the real port.
   Not wired into any library; run manually with
   [dune exec probi/spike_smtml/spike.exe]. *)

open Smtml
module Z3Batch = Solver.Batch (Z3_mappings)

let () =
  (* Fresh uninterpreted function symbol, mirroring [mk_fresh_func_decl] in
     invert_functions.ml: no [mk_fresh_func_decl] equivalent exists in smtml,
     so the freshness comes from a gensym'd name. Domain isn't declared on the
     symbol itself - it's inferred at [App] encode time from the actual
     argument expressions. *)
  let f_inv_sym = Symbol.make_const Ty.Ty_int "f_inv-1" in
  let x_sym = Symbol.make_var Ty.Ty_int "x" in
  let x = Expr.symbol x_sym in
  let f_inv_x = Expr.app f_inv_sym [ x ] in
  let f_inv_f_inv_x = Expr.app f_inv_sym [ f_inv_x ] in
  let lo = Expr.relop Ty.Ty_int Ty.Relop.Le (Expr.value (Value.Int Z.zero)) x in
  let hi =
    Expr.relop Ty.Ty_int Ty.Relop.Lt x (Expr.value (Value.Int (Z.of_int 10)))
  in
  let dom = Expr.Bool.and_ lo hi in
  let roundtrip = Expr.relop Ty.Ty_int Ty.Relop.Eq f_inv_f_inv_x x in
  let body = Expr.Bool.implies dom roundtrip in
  let forall_formula = Expr.forall [ x ] body in
  let solver = Z3Batch.create () in
  Z3Batch.add solver [ forall_formula ];
  (match Z3Batch.check solver [] with
  | `Sat ->
      print_endline "forall check: SAT (expected: identity is an involution)"
  | `Unsat -> print_endline "forall check: UNSAT (unexpected)"
  | `Unknown -> print_endline "forall check: UNKNOWN (unexpected)");
  (match Z3Batch.model solver with
  | Some model -> Printf.printf "model:\n%s\n" (Model.to_string model)
  | None -> print_endline "model: none");
  let y_sym = Symbol.make_var Ty.Ty_int "y" in
  let y = Expr.symbol y_sym in
  let exists_formula =
    Expr.exists [ y ]
      (Expr.relop Ty.Ty_int Ty.Relop.Eq y (Expr.value (Value.Int (Z.of_int 5))))
  in
  let solver2 = Z3Batch.create () in
  Z3Batch.add solver2 [ exists_formula ];
  match Z3Batch.check solver2 [] with
  | `Sat -> print_endline "exists check: SAT (expected)"
  | `Unsat -> print_endline "exists check: UNSAT (unexpected)"
  | `Unknown -> print_endline "exists check: UNKNOWN (unexpected)"
