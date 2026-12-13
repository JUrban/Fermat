(* ========================================================================= *)
(* The q-expansion of the modular invariant j = E4^3/Delta                   *)
(* (JINV_QEXPANSION):                                                        *)
(*   q j(z) = sum_(n>=0) c(n) q^n   on the upper half-plane                  *)
(* with integer c(n) and c(0) = 1, c(1) = 744, c(2) = 196884,                *)
(* c(3) = 21493760, that is, j = 1/q + 744 + 196884 q + 21493760 q^2 + ...   *)
(* (QJ_INTEGRAL, QJ_COEFF_SMALL).                                            *)
(*                                                                           *)
(* q j has a width-1 q-expansion (QEXP1_QJ): it is holomorphic on the        *)
(* upper half-plane                                                          *)
(* (QJ_HOLOMORPHIC), has period 1 by the invariance of j under T, and is     *)
(* bounded at infinity, since |q/Delta| <= 2 for large Im z (DELTA_BELOW)    *)
(* and E4 is bounded (QJ_BOUNDED). Delta/q = sum tau(n+1) q^n                *)
(* (QEXP1_DELTA_DIV_Q, from QEXPANSION_SHIFT) is a power series with integer *)
(* coefficients and constant term 1. Since (Delta/q) (q j) = E4^3 = E4 E8    *)
(* (EISNORM_4_SQUARED), the coefficients satisfy                             *)
(*   sum_(i<=n) tau(i+1) c(n-i) = a_(E4 E8)(n)                 (QJ_CAUCHY)   *)
(* and division by an integral power series with constant term 1 keeps       *)
(* multiples of m (ZMULTIPLE_UNIT_DIV, the general form of                   *)
(* ZMULTIPLE_DELTA_DIV of mf_sturmcong.ml). With m = 1 and the integrality   *)
(* of E4 E8 this gives QJ_INTEGRAL. The values follow from the relation at   *)
(* n = 0, ..., 3, with tau(1..4) = 1, -24, 252, -1472 (RTAU_3_4) and the     *)
(* coefficients 1, 240, 2160, 6720 of E4 and 1, 480, 61920, 1050240 of E8.   *)
(* ========================================================================= *)

needs "FLT/mf_sturmcong.ml";;
let mf_jexpansion_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Division by an integral power series with constant term 1 keeps           *)
(* multiples of m.                                                           *)
(* ------------------------------------------------------------------------- *)

let ZMULTIPLE_UNIT_DIV = prove
 (`!m d c J.
        d 0 = Cx(&1) /\ (!i. ?t. d i = Cx(real_of_int t)) /\
        (!n. n <= J ==> zmultiple m (vsum(0..n) (\i. d i * c(n - i))))
        ==> !n. n <= J ==> zmultiple m (c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `!n. n <= J ==> zmultiple m (vsum(0..n) (\i. d i * c(n - i)))` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; SUB_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `zmultiple m (vsum(1..n) (\i. d i * c(n - i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZMULTIPLE_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST1_TAC o SPEC `i:num`) THEN
    MATCH_MP_TAC ZMULTIPLE_LMUL THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c n = (c n + vsum(1..n) (\i. d i * c(n - i))) -
          vsum(1..n) (\i. d i * c(n - i))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[ZMULTIPLE_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* Delta/q = sum tau(n+1) q^n, and q j = q E4^3/Delta has a q-expansion.     *)
(* ------------------------------------------------------------------------- *)

let QEXP1_DELTA_DIV_Q = prove
 (`qexp1 (\z. modular_discriminant z / nome (&1) z) /\
   qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z) =
       \n. rtau(n + 1)`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. rtau(n + 1) * nome (&1) z pow n) sums
             (modular_discriminant z / nome (&1) z)) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&1`; `modular_discriminant`; `rtau`; `1`] QEXPANSION_SHIFT)
    THEN
    REWRITE_TAC[REAL_LT_01; COMPLEX_POW_1; ARITH_RULE `n < 1 <=> n = 0`] THEN
    REWRITE_TAC[FORALL_UNWIND_THM2; RTAU_0_1] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[rtau; REWRITE_RULE[qexp1] QEXP1_DELTA]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z) =
      \n. rtau(n + 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[qexp1]);;

let QJ_HOLOMORPHIC = prove
 (`(\z. nome (&1) z * klein_j z) holomorphic_on upper_halfplane`,
  REWRITE_TAC[klein_j] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[HOLOMORPHIC_ON_QNOME;
              REWRITE_RULE[ETA_AX] HOLOMORPHIC_ON_QNOME] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
              MODULAR_DISCRIMINANT_NONZERO] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`] THEN
  MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH]);;

let QJ_BOUNDED = prove
 (`bounded_at_infinity (\z. nome (&1) z * klein_j z)`,
  SUBGOAL_THEN `bounded_at_infinity (eisenstein_e 4)` MP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
    [`4`; `group_carrier modular_group`; `\A:mat2. Cx(&1)`] THEN
    REWRITE_TAC[GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:real`; `c1:real`] THEN DISCH_TAC THEN
  X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC DELTA_BELOW THEN
  MAP_EVERY EXISTS_TAC [`&2 * B pow 3`; `max c1 c2`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(eisenstein_e 4 z) <= B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(nome (&1) z) / &2 <=
      norm(modular_discriminant z)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `nome (&1) z` NORM_POS_LE) THEN
  MP_TAC(ISPEC `eisenstein_e 4 z` NORM_POS_LE) THEN
  UNDISCH_TAC `norm(eisenstein_e 4 z) <= B` THEN
  UNDISCH_TAC `norm(nome (&1) z) / &2 <= norm(modular_discriminant z)` THEN
  UNDISCH_TAC `~(norm(nome (&1) z) = &0)` THEN
  REWRITE_TAC[klein_j; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_POW]
  THEN
  SPEC_TAC(`norm(eisenstein_e 4 z)`,`e:real`) THEN
  SPEC_TAC(`norm(modular_discriminant z)`,`d:real`) THEN
  SPEC_TAC(`norm(nome (&1) z)`,`a:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a / d <= &2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:real) * e pow 3 / d = a / d * e pow 3` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POW_LE; REAL_POW_LE2]);;

let QEXP1_QJ = prove
 (`qexp1 (\z. nome (&1) z * klein_j z)`,
  REWRITE_TAC[qexp1] THEN MATCH_MP_TAC QCOEFF THEN
  REWRITE_TAC[REAL_LT_01; QJ_HOLOMORPHIC; QJ_BOUNDED] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`sl2_t`; `z:complex`] KLEIN_J_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[FRACTIONAL_LINEAR_T; MAT2_T_IN_SL2Z] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[QNOME_ADD_PERIOD; REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of q j: integrality and the first values.                *)
(* ------------------------------------------------------------------------- *)

let QJ_CAUCHY = prove
 (`!n. vsum(0..n) (\i. rtau(i + 1) *
                       qcoefficient (&1) (\z. nome (&1) z * klein_j z) (n - i))
                           =
       qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 8 z) n`,
  MP_TAC(ISPECL
         [`\z. modular_discriminant z / nome (&1) z`; `\z. nome (&1) z *
          klein_j z`]
         QEXP1_MUL) THEN
  REWRITE_TAC[QEXP1_DELTA_DIV_Q; QEXP1_QJ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
       (\z. modular_discriminant z / nome (&1) z * (nome (&1) z * klein_j z)) =
    qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 8 z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EISNORM_4_SQUARED) THEN
    REWRITE_TAC[klein_j] THEN
    MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let QJ_INTEGRAL = prove
 (`!n. ?x. integer x /\
  qcoefficient (&1) (\z. nome (&1) z * klein_j z) n = Cx x`,
  REWRITE_TAC[GSYM ZMULTIPLE_ONE] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`&1:int`; `\i. rtau(i + 1)`;
                 `qcoefficient (&1) (\z. nome (&1) z * klein_j z)`; `n:num`]
         ZMULTIPLE_UNIT_DIV) THEN
  REWRITE_TAC[QJ_CAUCHY] THEN ANTS_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; RTAU_0_1] THEN CONJ_TAC THENL
     [REWRITE_TAC[TAUZ] THEN MESON_TAC[];
      REWRITE_TAC[ZMULTIPLE_ONE] THEN
      MP_TAC(MATCH_MP ZQEXP_QCOEFF
        (MATCH_MP ZQEXP_MUL (CONJ ZQEXP_EISNORM_4 ZQEXP_EISNORM_8))) THEN
      SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL]]);;

let VSUM_NUMSEG_3 = prove
 (`!f:num->real^N. vsum(0..3) f = f 0 + f 1 + f 2 + f 3`,
  GEN_TAC THEN REWRITE_TAC[num_CONV `3`; VSUM_CLAUSES_NUMSEG; LE_0] THEN
  REWRITE_TAC[VSUM_NUMSEG_012; GSYM(num_CONV `3`); VECTOR_ADD_AC]);;

let RTAU_3_4 = prove
 (`rtau 3 = Cx(&252) /\ rtau 4 = --Cx(&1472)`,
  REWRITE_TAC[TAUZ; TAUZ_3; TAUZ_4; int_neg_th; int_of_num_th; CX_NEG]);;

let QJ_COEFF_SMALL = prove
 (`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0 = Cx(&1) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1 = Cx(&744) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 2 = Cx(&196884) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 3 = Cx(&21493760)`,
  MP_TAC(SPEC `3` QJ_CAUCHY) THEN MP_TAC(SPEC `2` QJ_CAUCHY) THEN
  MP_TAC(SPEC `1` QJ_CAUCHY) THEN MP_TAC(SPEC `0` QJ_CAUCHY) THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH] THEN
  REWRITE_TAC[VSUM_NUMSEG_012; VSUM_NUMSEG_3] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_4_8; DIVISOR_SUM_1; DSIGMA_2; DSIGMA_3;
              RTAU_0_1; RTAU_2; RTAU_3_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 3`,`c3:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 2`,`c2:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1`,`c1:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0`,`c0:complex`)
  THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* j = 1/q + 744 + 196884 q + 21493760 q^2 + ... with integer coefficients.  *)
(* ------------------------------------------------------------------------- *)

let JINV_QEXPANSION = prove
 (`?c. (!n. integer(c n)) /\
       c 0 = &1 /\ c 1 = &744 /\ c 2 = &196884 /\ c 3 = &21493760 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(c n) * nome (&1) z pow n) sums
                (nome (&1) z * klein_j z)) (from 0)`,
  MP_TAC QJ_INTEGRAL THEN REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num->real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC QJ_COEFF_SMALL THEN ASM_REWRITE_TAC[CX_INJ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[REWRITE_RULE[qexp1] QEXP1_QJ]);;
the_interface := mf_jexpansion_saved_interface;;
