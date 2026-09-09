(** Small [option] combinators missing from the version of [Base] this project
    builds against. *)

open Base

(** [first_some_thunk o f] is [o] when it is [Some _], and [f ()] otherwise.

    This is [Base.Option.first_some] with the second alternative evaluated only
    when the first one fails. Every use here is a fallback rule of the proof
    search whose alternatives are expensive -- an SMT invertibility query, a
    recursive search through the premise -- so evaluating the fallback when the
    preferred rule already answered is wasted work, not just an idiom.

    Same name and argument order as [Base.Option.first_some_thunk], which
    appears in later versions of [Base]: on an upgrade this module can go away
    and the call sites keep working. *)
let first_some_thunk (o : 'a option) (f : unit -> 'a option) : 'a option =
  match o with Some _ -> o | None -> f ()

let find_first_some_thunk : (unit -> 'a option) list -> 'a option =
  List.find_map ~f:(fun f -> f ())
