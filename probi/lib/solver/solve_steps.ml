(** Applies a (probably) non-invertible step depending on the top-level of Q. *)

open Ir.Types
open Ir.Distribution
open Ir.Expr
open Ir.Assertions
open Ir.Freevars
open Ir.Transformations
open State_t
open Distributions_utils
open Solve_goal_precise
open Normalizing_steps_t
open Normalizing_steps
open Base
open Base.Result
open Base.Result.Let_syntax

let c_unit_r (e : typed_expr) (mu : distribution) (v : identifier) :
    decorated_conditioning =
  let tau_v = output_type_of_distribution mu in
  let v_expr =
    {
      expr =
        Id
          {
            id = v;
            idx = None;
            tau = { var_type = TBasic tau_v; qualifier = VarConditioning };
          };
      tau = tau_v;
    }
  in
  {
    eta = mu;
    v;
    exprs = [ e ];
    p = Sure { expr = Binop (Equal, v_expr, e); tau = TBoolean } |> aoat;
  }

let c_frame_l ({ eta; v; exprs; p } : decorated_conditioning)
    (ps : assertion list) : assertion =
  Conditioning { eta; v; exprs; p = Star (p :: ps) |> aoat } |> aoat

(* Expects state to be normalized *)
let make_step_q (ctx : Z3.context) (vars : variables_environment) (state : goal)
    : goal list or_failure =
  let { lambda; gamma; p; q } = state in
  match q.p with
  | Pure _ | Sure _ -> solve_goal_precise ctx vars state >>| Fn.const []
  | Dist (e, mu) -> (
      (* First tries to find a matching distribution *)
      match find_matching_distr gamma e mu p with
      | None ->
          (* If it can't find any, fallback to SMT *)
          solve_goal_precise ctx vars state >>| Fn.const []
      | Some (_, _, _) -> return [])
  | Relational _ -> fail RelationalNotImplemented
  | And _ -> (
      (* Tries a few options, if they fail then gives-up *)
      (* Tries AND-SPLIT first *)
      match and_split state with
      | Fired states -> return states
      | NotFired { lambda; gamma; p; q } ->
          (* Tries to merge ands of distributions *)
          let new_q = merge_and_dist q in
          if is_and new_q |> Option.is_some then fail AndUnsolvable
          else return [ { lambda; gamma; p; q = new_q } ])
  | Exist (x, tau_x, q') ->
      return
        [ { lambda = lambda @ [ QIExistential (x, tau_x) ]; gamma; p; q = q' } ]
  | Conditioning { eta; v; exprs; p = _q' } -> (
      (* Q is a conditioning: looks for a matching distribution in P and applies C-CONS *)
      match
        List.find_map exprs ~f:(fun e -> find_matching_distr gamma e eta p)
      with
      | Some (p_match, ps', unifiers) ->
          (* applies the unifiers to Q and gamma *)
          let q' = List.fold unifiers ~init:q ~f:apply_unifier in
          let gamma' =
            List.map gamma ~f:(fun e ->
                List.fold unifiers ~init:e ~f:apply_unifier_expr)
          in
          (* now eta in Q should be equal to mu *)
          (* C-UNIT-R if p_match is Dist*)
          let p_cond =
            match p_match with
            | DMDist (e, mu) ->
                let v' = fresh_name ~prefix:v (fv q') in
                c_unit_r e mu v'
            | DMConditioning cond -> cond
          in
          (* C-FRAME-L *)
          let p' = c_frame_l p_cond ps' in
          (* C-CONS *)
          let new_state =
            Steps_spec.C_cons.c_cons_inner ~only_invertible:true
              { lambda; gamma = gamma'; p = p'; q = q' }
          in
          return [ Option.value_exn new_state ]
      (* Fallback to SMT *)
      | None -> solve_goal_precise ctx vars state >>| Fn.const [])
  | Star _ -> failwith "not implemented"
