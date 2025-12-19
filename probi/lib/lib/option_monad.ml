open Base.Option

type 'a t = 'a Base.Option.t

let ( >>= ) = ( >>= )
let ( let* ) = ( >>= )
let return = return
let empty = None
let ( >> ) = fun m1 m2 -> m1 >>= Fun.const m2

(* let rec sequenceM (xs : 'a t list) : 'a list t =
  match xs with
  | [] -> Some []
  | None :: _ -> None
  | Some x' :: xs ->
      let* xs' = sequenceM xs in
      return (x' :: xs') *)

let rec mapM (f : 'a -> 'b t) (xs : 'a list) : 'b list t =
  match xs with
  | [] -> Some []
  | x :: xs ->
      let* x' = f x in
      let* xs' = mapM f xs in
      return (x' :: xs')

let guard (b : bool) : unit t = if b then return () else empty
