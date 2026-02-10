open Ir.Assertions
open Ir.Utils
open State_t
open Assertions_utils
open Base
open Base.Option.Let_syntax

(** C-INTRO *)
let c_intro old_state : rule_output =
  let { p; q; gamma } = old_state in
  let untouched_output = ([ Goal old_state ], false) in
  (* Look for (a ~ mu) in both p and q *)
  let a_distr =
    find_matching_star_conjunct (Fn.compose Option.is_some is_dist) p q
    >>= fun l -> List.nth l 0
  in
  match a_distr with
  | None -> untouched_output
  | Some a_distr ->
      (* Check that it has some variables in common *)
      let ai, mu = a_distr |> is_dist |> Option.value_exn in
      let dist = Dist (ai, mu) in
      let dist_fv =
        Properties.FVS.union
          (Properties.FV.fv_indexed_aexpr ai)
          (Properties.FV.fv_distribution mu)
      in
      let p' = remove_from_top_level dist p in
      let q' = remove_from_top_level dist q in
      let p_fv = Properties.fv p' in
      let q_fv = Properties.fv q' in
      let pq_fv = Properties.FVS.union p_fv q_fv in
      let applicable =
        (not (Properties.FVS.disjoint dist_fv pq_fv))
        && Properties.is_precise q'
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
              (* TODO add |x = v| to P *)
              exprs = raise (Failure "put the expression here");
            }
          |> assertion_of_assertion_tree
        in
        ([ Goal { gamma; p = put_cond p; q = put_cond q } ], true)
