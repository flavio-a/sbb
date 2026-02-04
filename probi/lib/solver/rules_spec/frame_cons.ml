open Ir.Assertions
open State_t
open Assertions_utils
open Base

type frame_operation = Ignore | ToGamma of assertion | Remove

let is_ignore (op : frame_operation) : bool =
  match op with Ignore -> true | _ -> false

let option_of_frame_op (op : frame_operation) : assertion option =
  match op with ToGamma f -> Some f | _ -> None

(** Given a frame f, decides whether
    - leave it be
    - remove it from p and q but put it in Γ
    - remove it entirely *)
let scrutinize_frame assertion_defs (p, q) (f : assertion) :
    (assertion * assertion) * frame_operation =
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
    (* Else: Ignore *)
    ((p, q), Ignore)

(** FRAME-ELIM + FRAME-CONS *)
let frame_cons (_var_types, assertion_defs) old_state : rule_output =
  let { p; q; gamma } = old_state in
  let untouched_output = ([ Goal old_state ], false) in
  (* Look for all frames f shared between p and q *)
  let frames = find_matching_star_conjunct (Fn.const true) p q in
  match frames with
  | None -> untouched_output
  | Some frames ->
      let (newp, newq), new_frames =
        List.fold_map ~init:(p, q) ~f:(scrutinize_frame assertion_defs) frames
      in
      (* We don't care about "Ignore" frames *)
      let new_frames =
        List.filter ~f:(fun op -> not (is_ignore op)) new_frames
      in
      if List.is_empty new_frames then
        (* If there are no frames to work on, just return old_state *)
        untouched_output
      else
        (* Append the new frames *)
        let new_frames = List.filter_map new_frames ~f:option_of_frame_op in
        ([ Goal { gamma = new_frames @ gamma; p = newp; q = newq } ], true)
