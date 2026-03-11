(** Output of a step, and its monad *)

open State_t
open Base

let bind (v : 'a step_output) ~(f : 'a -> 'b step_output) : 'b step_output =
  match v with
  | Unsolvable reason -> Unsolvable reason
  | Solved -> Solved
  | Progress x -> f x

let return v = Progress v

module S = Monad.Make (struct
  type 'a t = 'a step_output

  let bind = bind
  let return = return
  let map = `Define_using_bind
end)

let fail reason = Unsolvable reason

let progress_if_true (b : bool) ~(error : failure_reason) : unit step_output =
  if b then return () else fail error

let of_option ~(error : failure_reason) (v : 'a Option.t) : 'a step_output =
  match v with None -> fail error | Some v -> return v

let of_or_error (v : 'a Or_error.t) : 'a step_output =
  match v with Ok x -> Progress x | Error err -> fail (Debug err)

let map_unsolvable ~(f : failure_reason -> failure_reason) (v : 'a step_output)
    : 'a step_output =
  match (v : 'a step_output) with
  | Unsolvable reason -> Unsolvable (f reason)
  | Solved | Progress _ -> v

(** Checks if all goals are Solved or unit, or if some failed *)
let all_solved (outputs : unit step_output list) : unit step_output =
  List.find_map outputs ~f:(fun o ->
      match o with Unsolvable _ -> Some o | Solved | Progress () -> None)
  |> Option.value ~default:(return ())

(** Short-circuiting version of fold. If something is unsolvable stops. If
    something is solved, ignores it and goes on *)
let fold_step_output ~(init : 'acc) ~(f : 'acc -> 'a -> 'acc step_output) :
    'a list -> 'acc step_output =
  List.fold_until ~init
    ~f:(fun acc x ->
      let res = f acc x in
      match res with
      | Unsolvable _ -> Stop res
      | Solved -> Continue acc
      | Progress acc' -> Continue acc')
    ~finish:return
