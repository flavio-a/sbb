open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

let frame_persistent_inner (state : goal) : goal * bool =
  (* Lifts sure (and pure) in P to the top of bunches *)
  let { lambda; gamma; p; q } = state in
  let p = sure_no_and p in
  match p.p with
  | Pure e | Sure e ->
      if is_valb e |> Option.value ~default:false then (state, false)
      else
        let new_gamma =
          (e |> split_and |> List.map ~f:normalize_equalities) @ gamma
        in
        ({ lambda; gamma = new_gamma; p = Star [] |> aoat; q }, true)
  | Star ps ->
      let pure_sures, rest =
        List.partition_map ps ~f:(fun p ->
            is_sure_pure p
            |> Option.map ~f:(fun e -> Base__.Either.First e)
            |> Option.value ~default:(Base__.Either.Second p))
      in
      let new_gamma =
        (List.concat_map pure_sures ~f:split_and
        |> List.map ~f:normalize_equalities)
        @ gamma
      in
      let new_p = Star rest |> aoat in
      ({ lambda; gamma = new_gamma; p = new_p; q }, List.length pure_sures > 0)
  | _ -> (state, false)

let frame_persistent = fire_of_flag ~f:frame_persistent_inner
