(** This file contains rules for simplification of the goal *)

open State
open Solver_assertions
open Assertions_utils

type rule = context -> single_goal -> single_goal * bool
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
  let gamma, p, q = old_state in
  (* Look for all frames f shared between p and q *)
  let frames = find_matching_star_conjunct (Fun.const true) p q in
  if Option.is_none frames then (old_state, false)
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
      (old_state, false)
    else
      (* Append the new frames *)
      let new_frames =
        List.filter_map
          (fun op -> match op with ToGamma f -> Some f | _ -> None)
          new_frames
      in
      ((new_frames @ gamma, newp, newq), true)

(** C-INTRO *)
let c_intro : rule =
 fun (_var_types, assertion_defs) old_state ->
  let defs, p, q = old_state in
  (* Look for (a ~ mu) in both p and q *)
  let adistr =
    Option.bind
      (find_matching_star_conjunct (Fun.compose Option.is_some is_dist) p q)
      (fun l -> List.nth_opt l 0)
  in
  if Option.is_none adistr then (old_state, false)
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
    if not applicable then (old_state, false)
    else
      (* Apply the rule *)
      let fresh = fresh_name pq_fv in
      let put_cond (p : assertion) =
        Conditioning (mu, fresh, p) |> assertion_of_assertion_tree
      in
      ((defs, put_cond p, put_cond q), true)
