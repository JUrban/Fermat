(* ========================================================================= *)
(* The derivative of Delta and Ramanujan's recursion for tau. From           *)
(* Delta' = 2 pi i E2 Delta (HAS_COMPLEX_DERIVATIVE_DELTA of mf_level1.ml):  *)
(*   D Delta = E2 Delta, i.e. serre 12 Delta = 0                             *)
(* (QDERIV_DELTA, SERRE_DELTA), and comparing the coefficients of q^n        *)
(* (QEXP1_QDERIV, QEXP1_MUL, VSUM_CONV_ENDS, tau(0) = 0), for n >= 1         *)
(*   (n - 1) tau(n) = -24 sum_(m=1)^(n-1) sigma(m) tau(n-m)                  *)
(* (TAU_RECURSION for rtau, TAUZ_RECURSION for the integer values tauz).     *)
(* From tau(1) = 1 and tau(2) = -24 it gives tau(3) = 252 and tau(4) = -1472 *)
(* (TAUZ_3, TAUZ_4, with sigma_k(3) = 1 + 3^k, DSIGMA_3).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "FLT/mf_ramanujanode.ml";;
let mf_taurec_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* D Delta = E2 Delta, and Ramanujan's recursion for tau.                    *)
(* ------------------------------------------------------------------------- *)

let QEXP1_DELTA = prove
 (`qexp1 modular_discriminant`,
  MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`12`; `1`] THEN
  SIMP_TAC[GAMMA0_1; CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;

let QDERIV_DELTA = prove
 (`!z. z IN upper_halfplane
  ==> qderiv modular_discriminant z = mf_e2 z * modular_discriminant z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qderiv] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE o
              MATCH_MP HAS_COMPLEX_DERIVATIVE_DELTA) THEN
  MP_TAC PI_NZ THEN MP_TAC II_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let TAU_RECURSION = prove
 (`!n. 1 <= n
       ==> Cx(&n - &1) * rtau n =
           --Cx(&24) *
           vsum (1..n-1) (\m. Cx(&(divisor_sum 1 m)) * rtau (n - m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (qderiv modular_discriminant) n =
       qcoefficient (&1) (\z. mf_e2 z * modular_discriminant z) n`
  MP_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    SIMP_TAC[QDERIV_DELTA];
    ALL_TAC] THEN
  SIMP_TAC[QEXP1_QDERIV; QEXP1_MUL; QEXP1_DELTA; QEXP1_E2; QCOEFF_E2] THEN
  REWRITE_TAC[GSYM rtau; ETA_AX] THEN
  REWRITE_TAC[SPEC `n:num` (GSYM rtau)] THEN
  ASM_SIMP_TAC[VSUM_CONV_ENDS] THEN
  SUBGOAL_THEN
   `vsum (1..n-1) (\i. e2coeff i * rtau (n - i)) =
    --Cx(&24) * vsum (1..n-1) (\m. Cx(&(divisor_sum 1 m)) * rtau (n - m))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[e2coeff] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[e2coeff; GSYM rtau; RTAU_0_1; CX_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let TAUZ_RECURSION = prove
 (`!n. 1 <= n
       ==> (&n - &1) * real_of_int(tauz n) =
           -- &24 *
           sum (1..n-1) (\m. &(divisor_sum 1 m) * real_of_int(tauz (n - m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` TAU_RECURSION) THEN ASM_REWRITE_TAC[TAUZ] THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_NEG; CX_INJ]);;

let DSIGMA_3 = prove
 (`!k. divisor_sum k 3 = 1 + 3 EXP k`,
  GEN_TAC THEN
  SUBGOAL_THEN `!d. d divides 3 <=> d = 1 \/ d = 3` ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THENL
     [MESON_TAC[PRIME_THREE_NUMERAL; prime];
      MESON_TAC[DIVIDES_1; DIVIDES_REFL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[divisor_sum] THEN
  REWRITE_TAC[SET_RULE `{d:A | d = a \/ d = b} = {a,b}`] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; EXP_ONE; ADD_CLAUSES]);;

let TAUZ_1 = prove
 (`tauz 1 = &1`,
  MP_TAC(SPEC `1` TAUZ) THEN REWRITE_TAC[RTAU_0_1] THEN
  REWRITE_TAC[CX_INJ] THEN ONCE_REWRITE_TAC[int_eq] THEN
  REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_TAC);;

let TAUZ_3 = prove
 (`tauz 3 = &252`,
  MP_TAC(SPEC `3` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIVISOR_SUM_1; DSIGMA_2; TAUZ_1; TAUZ_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_4 = prove
 (`tauz 4 = -- &1472`,
  MP_TAC(SPEC `4` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIVISOR_SUM_1; DSIGMA_2; DSIGMA_3; TAUZ_1; TAUZ_2; TAUZ_3] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;
the_interface := mf_taurec_saved_interface;;
