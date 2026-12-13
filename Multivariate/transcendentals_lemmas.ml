(* ========================================================================= *)
(* Lemmas on the complex exponential of a function and on square roots of    *)
(* natural numbers that the proofs of this repository use beside             *)
(* Multivariate/transcendentals.ml.                                          *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;

let HAS_COMPLEX_DERIVATIVE_CEXP_CHAIN = prove
 (`!f f' z.
     (f has_complex_derivative f') (at z)
     ==> ((\w. cexp(f w)) has_complex_derivative (f' * cexp(f z))) (at z)`,
  REWRITE_TAC[MATCH_MP HAS_COMPLEX_DERIVATIVE_CHAIN_UNIV
    HAS_COMPLEX_DERIVATIVE_CEXP]);;

let CX_SQRT_NUM_MUL = prove
 (`!n. Cx(sqrt(&n)) * Cx(sqrt(&n)) = Cx(&n)`,
  GEN_TAC THEN REWRITE_TAC[GSYM CX_MUL; GSYM REAL_POW_2] THEN
  SIMP_TAC[SQRT_POW_2; REAL_POS]);;

let CX_SQRT_NUM_EQ_0 = prove
 (`!n. Cx(sqrt(&n)) = Cx(&0) <=> n = 0`,
  REWRITE_TAC[CX_INJ; SQRT_EQ_0; REAL_OF_NUM_EQ]);;
