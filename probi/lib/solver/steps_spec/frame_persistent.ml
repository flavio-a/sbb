open Ir.Expr
open Ir.Assertions
open Ir.Transformations
open State_t
open Normalizing_steps_t
open Base

let frame_persistent_inner ({ lambda; gamma; p; q } : goal) : goal * bool =
  (* Lifts sure (and pure) in P to the top of bunches *)
  let p = sure_no_and p in
  match is_star p with
  | None -> ({ lambda; gamma; p; q }, false)
  | Some ps ->
      let pure_sures, rest =
        List.partition_map ps ~f:(fun p ->
            is_sure_pure p
            |> Option.map ~f:(fun e -> Base__.Either.First e)
            |> Option.value ~default:(Base__.Either.Second p))
      in
      let new_gamma =
        (List.concat_map pure_sures ~f:split_sure
        |> List.map ~f:normalize_equalities)
        @ gamma
      in
      let new_p = Star rest |> aoat in
      ({ lambda; gamma = new_gamma; p = new_p; q }, List.length pure_sures > 0)

let frame_persistent = fire_of_flag ~f:frame_persistent_inner
