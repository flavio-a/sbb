type ok_or_error = (unit, string) result

let ( let* ) = Result.bind

let monad_then (a : ('a, 'e) result) (b : ('b, 'e) result) : ('b, 'e) result =
  let* _ = a in
  b

let ( >> ) = monad_then
let ( >>= ) = Result.bind

let monad_iter (f : 'a -> (unit, 'e) result) (l : 'a list) : (unit, 'e) result =
  List.map f l |> List.fold_left monad_then (Ok ())

let error_assert (b : bool) (e : string) : ok_or_error =
  if b then Ok () else Error e
