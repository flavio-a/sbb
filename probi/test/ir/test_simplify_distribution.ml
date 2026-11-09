open Ir.Types
open Ir.Expr_gen
open Ir.Distribution
open Test_common.Build
open Base
module Show = Test_common.Show

let flip = BernoulliF 0.5
let ber25 = BernoulliF 0.25
let u4 = Uniform (BConst 4)
let bb = TPair (TBoolean, TBoolean)

(* A universal pair-typed distribution: a factor that is not a product. *)
let nu = dist_var "nu" bb

(* The binder over [mu], annotated as mk_bind wants it. *)
let x_over (mu : distribution) : pure_expr =
  bind_var "x" (output_type_of_distribution mu)

let simplify_bind (mu : distribution) (body : pure_expr -> pure_expr) : unit =
  bind_exn "x" mu (body (x_over mu))
  |> simplify_distribution |> Show.distribution

(* ========================================================================== *)
(* bind_of_marginal *)

let%expect_test "a marginal is the Bind selecting its leaves, in order" =
  let x, mu, e =
    bind_of_marginal (IndepProd (IndepProd (flip, u4), ber25)) [ 2; 0 ]
  in
  Bind (x, mu, e) |> Show.distribution;
  [%expect
    {| (#x_mg <- Ber(0.50) ⊗ U(4) ⊗ Ber(0.25); snd(#x_mg) , fst(fst(#x_mg))) |}]

let%expect_test "the body of a marginal has the marginal's type" =
  let x, mu, e =
    bind_of_marginal (IndepProd (IndepProd (flip, u4), ber25)) [ 0; 1; 2 ]
  in
  Show.basic_var_type e.tau;
  Show.basic_var_type
    (output_type_of_distribution (Marginal (Bind (x, mu, e), [ 0; 1; 2 ])));
  [%expect {|
    (Bool, (Int[4], Bool))
    (Bool, (Int[4], Bool))
    |}]

(* ========================================================================== *)
(* Bind: identity, Bind of Bind *)

let%expect_test "the identity push-forward is the distribution itself" =
  simplify_bind (IndepProd (flip, u4)) Fn.id;
  [%expect {| Ber(0.50) ⊗ U(4) |}]

let%expect_test "a Bind of a Bind composes the bodies" =
  let inner =
    bind_exn "y" u4
      (binop Plus (bind_var "y" (TIntegerBounded (BConst 4))) (int_lit 1))
  in
  simplify_bind inner (fun x -> binop Times x (int_lit 2));
  [%expect {| (y <- U(4); y + 1 * 2) |}]

let%expect_test "a Bind of a Bind whose composition is the identity collapses" =
  (* ¬ after ¬: the composed body simplifies to the binder. *)
  let inner = bind_exn "y" flip (unop Not (bind_var "y" TBoolean)) in
  simplify_bind inner (unop Not);
  [%expect {| Ber(0.50) |}]

(* ========================================================================== *)
(* Bind: tuples over a product *)

let%expect_test "a swap over a product is the swapped product" =
  simplify_bind (IndepProd (flip, u4)) (fun x -> pair (snd_e x) (fst_e x));
  [%expect {| U(4) ⊗ Ber(0.50) |}]

let%expect_test "a re-nesting over a product is the re-nested product" =
  simplify_bind
    (IndepProd (IndepProd (flip, u4), ber25))
    (fun x -> pair (fst_e (fst_e x)) (pair (snd_e (fst_e x)) (snd_e x)));
  [%expect {| Ber(0.50) ⊗ U(4) ⊗ Ber(0.25) |}]

let%expect_test "a half reading a whole subtree keeps it" =
  simplify_bind
    (IndepProd (IndepProd (flip, u4), ber25))
    (fun x -> pair (snd_e x) (fst_e x));
  [%expect {| Ber(0.25) ⊗ Ber(0.50) ⊗ U(4) |}]

let%expect_test
    "halves reading several factors each are push-forwards over them" =
  (* (a ⊕ c, b) over a ⊗ b ⊗ c: the first half reads factors 0 and 2, the
     second factor 1. *)
  simplify_bind
    (IndepProd (IndepProd (flip, u4), flip))
    (fun x -> pair (binop Xor (fst_e (fst_e x)) (snd_e x)) (snd_e (fst_e x)));
  [%expect {| (x <- Ber(0.50) ⊗ Ber(0.50); fst(x) ⊕ snd(x)) ⊗ U(4) |}]

let%expect_test "a pair-typed factor that is not a product is one factor" =
  simplify_bind (IndepProd (flip, nu)) (fun x -> pair (snd_e x) (fst_e x));
  [%expect {| nu ⊗ Ber(0.50) |}]

let%expect_test "a component of a non-product factor is a marginal of it" =
  simplify_bind
    (IndepProd (flip, nu))
    (fun x -> pair (fst_e (snd_e x)) (fst_e x));
  [%expect {| marginal(nu)[0] ⊗ Ber(0.50) |}]

let%expect_test "halves sharing a factor are correlated: no split" =
  simplify_bind
    (IndepProd (flip, u4))
    (fun x -> pair (fst_e x) (pair (fst_e x) (snd_e x)));
  [%expect {| (x <- Ber(0.50) ⊗ U(4); fst(x) , x) |}]

let%expect_test "a half reading nothing of the binder blocks the split" =
  (* No split, as the constant half has nothing to bind over; the factor
     neither half reads is pruned instead. *)
  simplify_bind (IndepProd (flip, u4)) (fun x -> pair (fst_e x) (bool_e true));
  [%expect {| (x <- Ber(0.50); x , true) |}]

let%expect_test "a factor neither half reads must have mass one to be dropped" =
  (* No split: U(0) would be dropped. The body is then a marginal, which keeps
     U(0) next to the factor read beside it. *)
  simplify_bind
    (IndepProd (IndepProd (flip, Uniform (BConst 0)), ber25))
    (fun x -> pair (fst_e (fst_e x)) (snd_e x));
  [%expect {| marginal(Ber(0.50) ⊗ U(0))[0] ⊗ Ber(0.25) |}]

let%expect_test "a swap over a non-product source is a marginal, not a product"
    =
  simplify_bind nu (fun x -> pair (snd_e x) (fst_e x));
  [%expect {| marginal(nu)[1, 0] |}]

(* ========================================================================== *)
(* Bind: projections *)

let%expect_test "a projection over a product is the factor" =
  simplify_bind
    (IndepProd (IndepProd (flip, u4), ber25))
    (fun x -> snd_e (fst_e x));
  [%expect {| U(4) |}]

let%expect_test "a projection to a whole subtree is the subtree" =
  simplify_bind (IndepProd (IndepProd (flip, u4), ber25)) fst_e;
  [%expect {| Ber(0.50) ⊗ U(4) |}]

let%expect_test "a projection of a non-product source is a marginal" =
  simplify_bind nu snd_e;
  [%expect {| marginal(nu)[1] |}]

let%expect_test "a tuple of projections with a leaf twice stays a Bind" =
  simplify_bind nu (fun x -> pair (fst_e x) (fst_e x));
  [%expect {| (x <- nu; fst(x) , fst(x)) |}]

let%expect_test "a projection whose nesting is not the marginal's" =
  (* fst x : ((Bool, Int[4]), Bool) whereas marginal(mu)[0, 1, 2] packs as
     (Bool, (Int[4], Bool)). Over a product the path selects the subtree, with
     its nesting; the source here is a Bind of the identity, simplified first. *)
  let mu =
    IndepProd (IndepProd (IndepProd (flip, u4), ber25), Uniform (BConst 2))
  in
  simplify_bind
    (Bind ("y", mu, bind_var "y" (output_type_of_distribution mu)))
    fst_e;
  [%expect {| Ber(0.50) ⊗ U(4) ⊗ Ber(0.25) |}];
  (* The same path over a non-product source of that type stays a Bind: a
     marginal would pack it differently. *)
  let nu3 =
    dist_var "nu3"
      (TPair (TPair (TPair (TBoolean, TBoolean), TBoolean), TBoolean))
  in
  simplify_bind nu3 fst_e;
  [%expect {| (x <- nu3; fst(x)) |}]

let%expect_test
    "a projection drops the other factors only if they have mass one" =
  (* Not the factor: a marginal, which keeps U(0). *)
  simplify_bind (IndepProd (flip, Uniform (BConst 0))) fst_e;
  [%expect {| marginal(Ber(0.50) ⊗ U(0))[0] |}]

(* ========================================================================== *)
(* Bind: pruning unread factors *)

let%expect_test "a body reading some factors binds over those alone" =
  simplify_bind
    (IndepProd (IndepProd (flip, u4), ber25))
    (fun x -> binop And (fst_e (fst_e x)) (snd_e x));
  [%expect {| (x <- Ber(0.50) ⊗ Ber(0.25); fst(x) ∧ snd(x)) |}]

let%expect_test "an unread factor of mass zero is not pruned" =
  simplify_bind
    (IndepProd (IndepProd (flip, Uniform (BConst 0)), ber25))
    (fun x -> binop And (fst_e (fst_e x)) (snd_e x));
  [%expect {| (x <- Ber(0.50) ⊗ U(0) ⊗ Ber(0.25); fst(fst(x)) ∧ snd(x)) |}]

let%expect_test "a body constant in the binder is a Dirac" =
  simplify_bind (IndepProd (flip, u4)) (fun _ -> bool_e true);
  [%expect {| ẟ((BooleanV true)) |}];
  (* Over a source that is not a product too. *)
  simplify_bind nu (fun _ -> bool_e true);
  [%expect {| ẟ((BooleanV true)) |}];
  (* On a variable. *)
  simplify_bind nu (fun _ -> var_e ~qualifier:VarUniversal "a" TBoolean);
  [%expect {| ẟ(a) |}];
  (* Any other expression binds over U(1). *)
  simplify_bind nu (fun _ ->
      unop Not (var_e ~qualifier:VarUniversal "a" TBoolean));
  [%expect {| (x <- U(1); ¬(a)) |}];
  (* Not over a source of mass zero. *)
  simplify_bind (IndepProd (flip, Uniform (BConst 0))) (fun _ -> bool_e true);
  [%expect {| (x <- Ber(0.50) ⊗ U(0); true) |}]

(* ========================================================================== *)
(* Bind: absorbing Diracs *)

let a_int = ident ~qualifier:VarUniversal "a" TInteger
let b_int = ident ~qualifier:VarUniversal "b" TInteger

let%expect_test "a body over Diracs only is the Dirac on the body" =
  simplify_bind
    (IndepProd (DeltaI a_int, DeltaI b_int))
    (fun x -> binop Plus (fst_e x) (snd_e x));
  [%expect {| (x <- U(1); a + b) |}]

let%expect_test "a Dirac factor is substituted, the others stay bound" =
  simplify_bind
    (IndepProd (DeltaI a_int, u4))
    (fun x -> binop Plus (fst_e x) (snd_e x));
  [%expect {| (x <- U(4); a + x) |}];
  simplify_bind
    (IndepProd (IndepProd (flip, DeltaV (IntegerV 3)), u4))
    (fun x -> ternary TInteger (fst_e (fst_e x)) (snd_e (fst_e x)) (snd_e x));
  [%expect {| (x <- Ber(0.50) ⊗ U(4); fst(x) ? 3 : snd(x)) |}]

let%expect_test "a projection on a Dirac factor is that Dirac" =
  simplify_bind (IndepProd (DeltaV (IntegerV 3), DeltaI a_int)) snd_e;
  [%expect {| ẟ(a) |}]

(* ========================================================================== *)
(* Marginal *)

let%expect_test "every leaf in order is the distribution itself" =
  Marginal (IndepProd (flip, u4), [ 0; 1 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| Ber(0.50) ⊗ U(4) |}];
  (* Not when the packing differs: a left-nested product of three. *)
  Marginal (IndepProd (IndepProd (flip, u4), ber25), [ 0; 1; 2 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(Ber(0.50) ⊗ U(4) ⊗ Ber(0.25))[0, 1, 2] |}]

let%expect_test "a marginal of a marginal composes" =
  Marginal (Marginal (nu, [ 1; 0 ]), [ 1 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(nu)[0] |}]

let%expect_test "a marginal inside one factor of a product is of that factor" =
  Marginal (IndepProd (flip, nu), [ 2; 1 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(nu)[1, 0] |}]

let%expect_test "a marginal drops the other factor only if it has mass one" =
  Marginal (IndepProd (Uniform (BConst 0), nu), [ 2; 1 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(U(0) ⊗ nu)[2, 1] |}]

let%expect_test
    "one leaf of the first factor then the second factor's is a product" =
  Marginal (IndepProd (nu, u4), [ 1; 2 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(nu)[1] ⊗ U(4) |}];
  (* Two leaves of the first factor would pack differently: left alone. *)
  Marginal (IndepProd (nu, u4), [ 0; 1; 2 ])
  |> simplify_distribution |> Show.distribution;
  [%expect {| marginal(nu ⊗ U(4))[0, 1, 2] |}]
