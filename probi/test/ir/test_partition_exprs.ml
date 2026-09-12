(** [Assertions.partition_exprs]: the aliases of a conditioning variable, read
    off the body every time. *)

open Ir.Types
open Ir.Program_states
open Ir.Expr
open Ir.Distribution
open Ir.Assertions
open Test_common.Build
open Base
module Show = Test_common.Show

let cond_var (v : string) (tau : basic_var_type) : typed_expr =
  var_e ~qualifier:VarConditioning v tau

let eq (a : typed_expr) (b : typed_expr) : typed_expr =
  binop_at Equal TBoolean a b

let sure (e : typed_expr) : assertion = Sure e |> aoat
let star (ps : assertion list) : assertion = Star ps |> aoat

let print_partition (eta : distribution) (v : string) (p : assertion) : unit =
  partition_exprs { eta; v; p }
  |> List.map ~f:Ir.Printer.string_of_expr
  |> String.concat ~sep:"; " |> Printf.sprintf "[%s]" |> Show.line

let x = var_e "x" TBoolean
let y = var_e "y" TBoolean
let a = var_e "a" TBoolean
let b = var_e "b" (TIntegerBounded 10)
let c = var_e "c" TBoolean
let flip = BernoulliF 0.5
let mu_ab = dist_var "mu" (TPair (TBoolean, TIntegerBounded 10))
let v_bool = cond_var "v" TBoolean
let v_ab = cond_var "v" (TPair (TBoolean, TIntegerBounded 10))

(* ========================================================================== *)
(* Direct aliases *)

let%expect_test "an alias is found either way round" =
  print_partition flip "v" (sure (eq x v_bool));
  [%expect {| [x{1}] |}];
  print_partition flip "v" (sure (eq v_bool x));
  [%expect {| [x{1}] |}]

let%expect_test "all aliases, in body order, and only equations on v" =
  star
    [
      sure (eq v_bool x);
      sure (eq a c);
      sure (binop_at NotEqual TBoolean v_bool c);
      aoat (Dist (a, flip));
      sure (eq y v_bool);
    ]
  |> print_partition flip "v";
  [%expect {| [x{1}; y{1}] |}]

let%expect_test "an alias is found inside a ∧ and under a nested bunch" =
  star
    [
      sure (binop_at And TBoolean (eq a c) (eq v_bool x));
      And [ aoat (Dist (a, flip)); sure (eq v_bool y) ] |> aoat;
    ]
  |> print_partition flip "v";
  [%expect {| [x{1}; y{1}] |}]

let%expect_test "a repeated alias is listed once" =
  star [ sure (eq v_bool x); sure (eq x v_bool) ] |> print_partition flip "v";
  [%expect {| [x{1}] |}]

let%expect_test "no alias: not a partition" =
  let p = sure (eq a c) in
  print_partition flip "v" p;
  [%expect {| [] |}];
  (Conditioning { eta = flip; v = "v"; p } |> aoat).precise |> Show.bool;
  [%expect {| false |}]

(* ========================================================================== *)
(* Pair reassembly *)

let%expect_test "a pair alias is put together from its projections" =
  sure (binop_at And TBoolean (eq (fst_e v_ab) a) (eq (snd_e v_ab) b))
  |> print_partition mu_ab "v";
  [%expect {| [(a{1} , b{1})] |}];
  star [ sure (eq (fst_e v_ab) a); sure (eq b (snd_e v_ab)) ]
  |> print_partition mu_ab "v";
  [%expect {| [(a{1} , b{1})] |}]

let%expect_test "half a pair is no alias" =
  sure (eq (fst_e v_ab) a) |> print_partition mu_ab "v";
  [%expect {| [] |}]

let%expect_test "direct aliases come before the reassembled ones" =
  star
    [
      sure (eq (fst_e v_ab) a);
      sure (eq v_ab (pair x b));
      sure (eq (snd_e v_ab) b);
    ]
  |> print_partition mu_ab "v";
  [%expect {| [(x{1} , b{1}); (a{1} , b{1})] |}]

let%expect_test "every alias of a component makes a pair" =
  star
    [
      sure (eq (fst_e v_ab) a);
      sure (eq (fst_e v_ab) c);
      sure (eq (snd_e v_ab) b);
    ]
  |> print_partition mu_ab "v";
  [%expect {| [(a{1} , b{1}); (c{1} , b{1})] |}]

let%expect_test "a nested pair reassembles through both levels" =
  let tau = TPair (TPair (TBoolean, TIntegerBounded 10), TBoolean) in
  let v = cond_var "v" tau in
  let mu = dist_var "mu" tau in
  star
    [
      sure (eq (fst_e (fst_e v)) a);
      sure (eq (snd_e (fst_e v)) b);
      sure (eq (snd_e v) c);
    ]
  |> print_partition mu "v";
  [%expect {| [((a{1} , b{1}) , c{1})] |}];
  (* The inner pair stated whole, the outer one split *)
  star [ sure (eq (fst_e v) (pair a b)); sure (eq (snd_e v) c) ]
  |> print_partition mu "v";
  [%expect {| [((a{1} , b{1}) , c{1})] |}]

let%expect_test "the body c_unit_r makes for a pair-typed expression" =
  (* [Solve_steps.c_unit_r] builds [|v = (a, b)|] and simplifies it on the
     spot, which splits it into the components: the pair is still an alias. *)
  eq v_ab (pair a b) |> simplify_expr |> Ir.Printer.string_of_expr |> Show.line;
  [%expect {| ((a{1} = fst(v)) ∧ (b{1} = snd(v))) |}];
  eq v_ab (pair a b) |> simplify_expr |> sure |> print_partition mu_ab "v";
  [%expect {| [(a{1} , b{1})] |}]

(* ========================================================================== *)
(* Nothing cached: the aliases follow the body *)

let%expect_test "an alias that appears after instantiation is seen" =
  let q = var_e "q" TBoolean in
  let p = sure (eq q (binop_at Xor TBoolean v_bool c)) in
  print_partition flip "v" p;
  [%expect {| [] |}];
  let p' =
    replace_var (ident "c" TBoolean) (BooleanV false) p |> Or_error.ok_exn
  in
  Ir.Printer.string_of_assertion p' |> Show.line;
  [%expect {| |(q{1} = v)| |}];
  print_partition flip "v" p';
  [%expect {| [q{1}] |}]
