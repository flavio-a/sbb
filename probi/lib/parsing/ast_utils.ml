(* This file contains some static checks applied to the parser *)

(* Static distinction between program and logical variables *)
let is_program_variable (id : Ast.identifier) : bool =
     String.starts_with ~prefix:"x" id
  || String.starts_with ~prefix:"y" id
  || String.starts_with ~prefix:"z" id
  || String.starts_with ~prefix:"w" id
;;
