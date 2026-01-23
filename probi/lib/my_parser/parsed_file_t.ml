(* Definitions of data structures used to hold the result of a file parsing *)

type parsed_file_ast = {
  ast_variables_types : Ast.Types.variables_types;
  ast_assertion_definitions : Ast.Types.assertion_definitions;
  ast_p : Ast.Syntax.assertion;
  ast_q : Ast.Syntax.assertion;
}

type parsed_file_ir = {
  variables_types : Ir.Types.variables_types;
  assertion_definitions : Ir.Assertions.assertion Ir.Types.definitions;
  p : Ir.Assertions.assertion;
  q : Ir.Assertions.assertion;
}
