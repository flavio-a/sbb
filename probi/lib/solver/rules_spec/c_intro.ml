open Ir.Assertions
open Ir.Utils
open State_t
open Assertions_utils
open Base

(** C-INTRO *)
let c_intro (_var_types, assertion_defs) old_state : rule_output =
  let { p; q; gamma } = old_state in
  let untouched_output = ([ Goal old_state ], false) in
  (* Look for (a ~ mu) in both p and q *)
  let adistr =
    Option.bind
      (find_matching_star_conjunct (Fn.compose Option.is_some is_dist) p q)
      ~f:(fun l -> List.nth l 0)
  in
  if Option.is_none adistr then untouched_output
  else
    (* Check that it has some variables in common *)
    let ai, mu = Option.value_exn (Option.bind adistr ~f:is_dist) in
    let dist = Dist (ai, mu) in
    let dist_fv =
      Properties.FVS.union
        (Properties.FV.fv_indexed_aexpr ai)
        (Properties.FV.fv_distribution mu)
    in
    let p' = remove_from_top_level dist p in
    let q' = remove_from_top_level dist q in
    let p_fv = Properties.fv assertion_defs p' in
    let q_fv = Properties.fv assertion_defs q' in
    let pq_fv = Properties.FVS.union p_fv q_fv in
    let applicable =
      (not (Properties.FVS.disjoint dist_fv pq_fv))
      && Properties.is_precise assertion_defs q'
    in
    if not applicable then untouched_output
    else
      (* Apply the rule *)
      let fresh = fresh_name pq_fv in
      let put_cond (p : assertion) =
        Conditioning
          {
            eta = mu;
            v = fresh;
            p;
            exprs = raise (Failure "put the expression here");
          }
        |> assertion_of_assertion_tree
      in
      ([ Goal { gamma; p = put_cond p; q = put_cond q } ], true)
