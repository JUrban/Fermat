(* ========================================================================= *)
(* Lemmas on real series, on reflected intervals and derivatives, and on     *)
(* periodic functions of the argument that the proofs of this repository use *)
(* beside Multivariate/realanalysis.ml.                                      *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

let REAL_TERM_LE_INFSUM = prove
 (`!(f:num->real) j.
        (!i. &0 <= f i) /\ real_summable (from 0) f
        ==> f j <= real_infsum (from 0) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `from 0`; `{j:num}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; SUM_SING]);;

let IMAGE_CONST_SUB_REAL_INTERVAL = prove
 (`!a b c:real.
        IMAGE (\x. c - x) (real_interval[a,b]) = real_interval[c - b,c - a]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `y:real` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `c - y:real` THEN ASM_REAL_ARITH_TAC]);;

let HAS_REAL_DERIVATIVE_CONST_SUB_WITHIN = prove
 (`!(f:real->real) f' a b c x.
        (f has_real_derivative f') (atreal (c - x) within real_interval[a,b])
        ==> ((\x. f(c - x)) has_real_derivative --f')
            (atreal x within real_interval[c - b,c - a])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real. (f:real->real)(c - x)) = f o (\x. c - x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `--(f':real) = f' * (&0 - &1)`) THEN
  MATCH_MP_TAC REAL_DIFF_CHAIN_WITHIN THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID];
    REWRITE_TAC[IMAGE_CONST_SUB_REAL_INTERVAL;
                REAL_ARITH `c - (c - a:real) = a`] THEN
    ASM_REWRITE_TAC[]]);;

let REAL_CONTINUOUS_AT_PERIODIC_ARG_SUB = prove
 (`!(r:real->real) (q:complex) (z:complex).
        r real_continuous_on (:real) /\ (!x:real. r(x + &2 * pi) = r x) /\
        ~(z = q)
        ==> (\w:complex. r(Arg(w - q))) real_continuous (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:real->real`; `z - q:complex`]
    REAL_CONTINUOUS_AT_PERIODIC_ARG) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0; REAL_CONTINUOUS_CONTINUOUS] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `Cx o (\w:complex. (r:real->real)(Arg(w - q))) =
    (Cx o (\w:complex. r(Arg w))) o (\w:complex. w - q)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_CONST; CONTINUOUS_AT_ID]);;
