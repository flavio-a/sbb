(** This file contains rules for simplification of the goal *)

open Ir.Types
open Ir.Assertions
open Ir.Utils
open State
open Assertions_utils

type rule = context -> single_goal -> quantified_goal list * bool
(** A rule operates on a single goal. First it checks for applicability (which
    may change the annotations in the state), and then if possible it fires. The
    additional boolean records whether the rule was fired or not. *)

(* ========================== Invertible rules ============================== *)

type frame_operation = Ignore | ToGamma of assertion | Remove

let is_ignore (op : frame_operation) : bool =
  match op with Ignore -> true | _ -> false

(** FRAME-ELIM + FRAME-CONS *)
let frame_cons : rule =
 fun (_var_types, assertion_defs) old_state ->
  let p, q = (old_state.p, old_state.q) in
  let untouched_output = ([ Goal old_state ], false) in
  (* Look for all frames f shared between p and q *)
  let frames = find_matching_star_conjunct (Fun.const true) p q in
  if Option.is_none frames then untouched_output
  else
    let scrutinize_frame (p, q) (f : assertion) :
        (assertion * assertion) * frame_operation =
      (* Given a frame f, decides whether
         - leave it be
         - remove it from p and q but put it in Γ
         - remove it entirely
      *)
      let p' = remove_from_top_level f.p p in
      let q' = remove_from_top_level f.p q in
      let p_fv = Properties.fv assertion_defs p' in
      let q_fv = Properties.fv assertion_defs q' in
      let pq_fv = Properties.FVS.union p_fv q_fv in
      let f_fv = Properties.fv assertion_defs f in
      if Properties.FVS.disjoint f_fv pq_fv then
        (* fv(f) disjoint from fv(p)+fv(q): Remove *)
        ((p', q'), Remove)
      else if Properties.is_persistent assertion_defs f then
        (* fv(f) not disjoint, but frame is persistent: ToGamma *)
        ((p', q'), ToGamma f)
      else
        (* Else: ignore *)
        ((p, q), Ignore)
    in
    let (newp, newq), new_frames =
      Option.get frames |> List.fold_left_map scrutinize_frame (p, q)
    in
    (* We don't care about "Ignore" frames *)
    let new_frames = List.filter (fun op -> not (is_ignore op)) new_frames in
    if List.is_empty new_frames then
      (* If there are no frames to work on, just return old_state *)
      untouched_output
    else
      (* Append the new frames *)
      let new_frames =
        List.filter_map
          (fun op -> match op with ToGamma f -> Some f | _ -> None)
          new_frames
      in
      ( [ Goal { gamma = new_frames @ old_state.gamma; p = newp; q = newq } ],
        true )

(** C-INTRO *)
let c_intro : rule =
 fun (_var_types, assertion_defs) old_state ->
  let p, q = (old_state.p, old_state.q) in
  let untouched_output = ([ Goal old_state ], false) in
  (* Look for (a ~ mu) in both p and q *)
  let adistr =
    Option.bind
      (find_matching_star_conjunct (Fun.compose Option.is_some is_dist) p q)
      (fun l -> List.nth_opt l 0)
  in
  if Option.is_none adistr then untouched_output
  else
    (* Check that it has some variables in common *)
    let ai, mu = Option.get (Option.bind adistr is_dist) in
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
      ( [ Goal { gamma = old_state.gamma; p = put_cond p; q = put_cond q } ],
        true )

(** C-CONS *)
let c_cons : rule =
 fun (_var_types, _assertion_defs) old_state ->
  let p, q = (old_state.p, old_state.q) in
  let untouched_output = ([ Goal old_state ], false) in
  (* Check that both p and q are conditioning with the same eta at top level *)
  match (is_conditioning p, is_conditioning q) with
  | None, _ | _, None -> untouched_output
  | ( Some { eta = etap; v = vp; p = p'; exprs = _exprsp },
      Some { eta = etaq; v = vq; p = q'; exprs = _exprsq } ) ->
      if etap != etaq then untouched_output
      else
        (* Apply the rule *)
        let tau_vp : annotated_var_type =
          {
            var_type = TBasic (Ir.Utils.output_type_of_distribution etap);
            qualifier = VarConditioning;
          }
        in
        let q'' = Ir.Rename.rename_variable vq { id = vp; tau = tau_vp } q' in
        ( [
            UniversalD
              ( vp,
                Ir.Utils.support_of_distribution etap,
                Goal { gamma = old_state.gamma; p = p'; q = q'' } );
          ],
          true )
