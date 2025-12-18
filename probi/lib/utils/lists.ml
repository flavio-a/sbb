
let index_of (xs : 'a list) (v : 'a) : int option =
  List.find_mapi (fun i x -> if x = v then Some i else None) xs
