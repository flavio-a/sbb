(** Output of a step, and its monad *)

open Ir.Types
open Unifiers
open State_t
open Precise_assertions.Make_precise_assertion
open Base

type introduced_evar = { qi : quantified_identifier; anchor : identifier }
[@@deriving eq]
(** An existential a step added to [Λ] mid-search, and where: [qi] was inserted
    immediately before [anchor]. Recorded so that a [Λ] built from a snapshot
    taken before the step ran -- {!Solve_steps.instantiate_conditioning_var}'s
    per-branch [Λ] -- can be brought up to date with it, rather than the step's
    unifiers mentioning an evar the snapshot has never heard of. *)

type step_info = { unifiers : unifier list; introduced : introduced_evar list }
[@@deriving eq]
(** The type of extra information that can be produced by a step. Useful to
    thread state through sequences of calls.

    Both lists are newest-first: recording prepends. A unifier may mention an
    evar bound by a later (hence earlier in the list) unifier, so whoever
    applies the list to a goal that has seen none of them must apply it
    oldest-first -- see {!apply_unifiers_recorded}. *)

let default_step_info = { unifiers = []; introduced = [] }

type 'a step_output =
  | Unsolvable of failure_reason
  | Progress of 'a * step_info
[@@deriving eq]

type 'a step_stmonad = step_info -> 'a step_output

let bind (v : step_info -> 'a step_output)
    ~(f : 'a -> step_info -> 'b step_output) (info : step_info) : 'b step_output
    =
  match v info with
  | Unsolvable reason -> Unsolvable reason
  | Progress (x, info') -> f x info'

let return v info = Progress (v, info)

module S = Monad.Make (struct
  type 'a t = step_info -> 'a step_output

  let bind = bind
  let return = return
  let map = `Define_using_bind
end)

let fail reason _ = Unsolvable reason

let run_step_state (st : 'a step_stmonad) : 'a step_output =
  st default_step_info

let show_unit_step_output (o : unit step_output) : string =
  match o with
  | Progress ((), _) -> "Solved"
  | Unsolvable reason -> "Unsolvable: " ^ show_failure_reason reason

let progress_if_true (b : bool) ~(error : failure_reason) (info : step_info) :
    unit step_output =
  if b then return () info else fail error info

let of_option ~(error : failure_reason) (v : 'a Option.t) (info : step_info) :
    'a step_output =
  match v with None -> fail error info | Some v -> return v info

let of_precise_encoding (v : ('a, precise_encoding_failure) Result.t)
    (info : step_info) : 'a step_output =
  match v with
  | Ok x -> Progress (x, info)
  | Error (Imprecise _) -> fail NotPrecise info
  | Error (NotEncodable _) -> fail PreciseNotEncodable info

let of_or_error (v : 'a Or_error.t) (info : step_info) : 'a step_output =
  match v with Ok x -> Progress (x, info) | Error err -> fail (Debug err) info

let map_unsolvable ~(f : failure_reason -> failure_reason) (v : 'a step_stmonad)
    (info : step_info) : 'a step_output =
  let v = v info in
  match v with Unsolvable reason -> Unsolvable (f reason) | Progress _ -> v

(** Checks if all goals are Solved or unit, or if some failed *)
let all_solved (outputs : unit step_stmonad list) (info : step_info) :
    unit step_output =
  List.fold_until outputs ~init:info
    ~f:(fun info o ->
      let o' = o info in
      match o' with
      | Unsolvable _ -> Stop o'
      | Progress ((), info') -> Continue info')
    ~finish:(fun info -> return () info)

(** Short-circuiting version of fold. If something is unsolvable stops. If
    something is solved, ignores it and goes on *)
let fold_step_output ~(init : 'acc) ~(f : 'acc -> 'a -> 'acc step_stmonad)
    (xs : 'a list) (info : step_info) : 'acc step_output =
  List.fold_until xs ~init:(init, info)
    ~f:(fun (acc, info) x ->
      let res = f acc x info in
      match res with
      | Unsolvable _ -> Stop res
      | Progress (acc', info') -> Continue (acc', info'))
    ~finish:(fun (o, info) -> return o info)

(** State monad get *)
let get (info : step_info) : step_info step_output = return info info

(** State monad put *)
let put (new_info : step_info) (_old_info : step_info) : unit step_output =
  return () new_info

let modify_unifiers (f : unifier list -> unifier list) : unit step_stmonad =
  bind get ~f:(fun info -> put { info with unifiers = f info.unifiers })

(** Records that a step inserted [evars] into [Λ], given in the order they now
    sit there; see {!introduced_evar}. Reversed on the way in, so that the
    recorded list is newest-first through and through. *)
let record_introduced (evars : introduced_evar list) : unit step_stmonad =
  bind get ~f:(fun info ->
      put { info with introduced = List.rev evars @ info.introduced })

(** Applies a newest-first list of recorded unifiers to a goal that has seen
    none of them: oldest first, so that an evar a unifier introduces on its
    right-hand side is then bound by the later unifier that binds it. *)
let apply_unifiers_recorded (unifiers : unifier list)
    (q : Ir.Assertions.assertion) : Ir.Assertions.assertion =
  apply_unifiers (List.rev unifiers) q

let apply_unifiers_recorded_expr (unifiers : unifier list)
    (e : Ir.Expr.typed_expr) : Ir.Expr.typed_expr =
  apply_unifiers_expr (List.rev unifiers) e
