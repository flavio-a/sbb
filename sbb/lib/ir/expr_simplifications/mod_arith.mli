(** Domain-specific simplification: modular arithmetic.

    Under an outer reduction [_ % p] by an integer literal [p > 0], every inner
    reduction [_ % p] by the same literal that is reachable through a chain of
    [+], [-] and [*] is redundant:

    {v
     ((e % p) + e') % p  -->  (e + e') % p
    ((e % p) * (e' % p)) % p  -->  (e * e') % p
    (((e % p) - e') * e'') % p  -->  ((e - e') * e'') % p
    (e % p) % p  -->  e % p
    v}

    This is the fact that reduction modulo [p] is a ring homomorphism
    [Z -> Z/pZ]. It holds for the Euclidean [%] (result in [\[0, p)]) that both
    [Expr_gen.eval_binop] ([Base.Int.( % )]) and the Z3 encoding
    ([Integer.mk_mod]) use, which is why [p] must be a positive literal: for a
    non-literal modulus the two sides could not be recognized as the same
    number, and for [p <= 0] the semantics of [%] is not the Euclidean one.

    It shows up constantly in cryptographic schemes (a masked value reduced
    modulo [p] is combined with something and reduced again), and Z3 struggles
    with it, so it is done syntactically here. *)

val simplify : 'd Expr_types.typed_expr -> 'd Expr_types.typed_expr
(** Applies the rewrite everywhere in the expression, bottom-up. Returns the
    input itself (physically) when nothing fires, so callers can cheaply detect
    whether anything changed. Never looks inside a distribution: the two
    constructors holding one are leaves. *)
