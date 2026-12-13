(* ========================================================================= *)
(* Ramanujan's differential equations for E2, E4, E6, and the divisor-sum    *)
(* convolutions they give. With D = qderiv = q d/dq (mf_serre.ml):           *)
(*   12 D E2 = E2^2 - E4              (RAMANUJAN_E2)                         *)
(*    3 D E4 = E2 E4 - E6             (RAMANUJAN_E4)                         *)
(*    2 D E6 = E2 E6 - E4^2           (RAMANUJAN_E6)                         *)
(* For n >= 1, with S_ab(n) = sum_(m=1)^(n-1) sigma_a(m) sigma_b(n-m),       *)
(*   12 S_11(n) + 6 n sigma(n) = 5 sigma_3(n) + sigma(n)                     *)
(*   240 S_13(n) + sigma(n) + 30 n sigma_3(n)                                *)
(*       = 21 sigma_5(n) + 10 sigma_3(n)                                     *)
(*   504 S_15(n) + 42 n sigma_5(n)                                           *)
(*       = 20 sigma_7(n) + 21 sigma_5(n) + sigma(n)                          *)
(* (SIGMA_CONVOLUTION, SIGMA_SIGMA3_CONVOLUTION, SIGMA_SIGMA5_CONVOLUTION).  *)
(*                                                                           *)
(* The equations. A modular form of even weight 4 <= m < 12 for SL2(Z) is    *)
(* its constant coefficient times E_m (LEVEL_ONE_SMALL_EISNORM). Hence       *)
(* 12 D E2 - E2^2, in M_4 by E2_QDERIV_MODULAR, is -E4; the Serre            *)
(* derivatives serre 4 E4 in M_6 and serre 6 E6 in M_8 (SERRE_MODULAR_FORM)  *)
(* are -E6/3 and -E8/2 (SERRE_EISNORM_4, SERRE_EISNORM_6), and E8 = E4^2     *)
(* (EISNORM_4_SQUARED).                                                      *)
(*                                                                           *)
(* The convolutions. The coefficients of n on both sides (E2_QDERIV_QEXP1,   *)
(* SERRE_QEXP1) are Cauchy products of E2 = 1 - 24 sum sigma(n) q^n with E2, *)
(* E4 or E6; their end terms split off (VSUM_CONV_ENDS) and the middle sums  *)
(* are S_11, S_13, S_15 times 576, -5760 and 12096.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 11 theorems of this file are kept.   *)

needs "FLT/mf_serre.ml";;
let mf_ramanujanode_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Ramanujan's equations for E2, E4 and E6.                                  *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_SMALL_EISNORM = prove
 (`!m g. modular_form m (group_carrier modular_group) g /\ 4 <= m /\ m < 12 /\
  EVEN m
         ==> !z. z IN upper_halfplane
             ==> g z = qcoefficient (&1) g 0 * eisenstein_e m z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `g:complex->complex`]
    MODULAR_FORM_LEVEL_ONE_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `\z. g z - qcoefficient (&1) g 0 * eisenstein_e m z`]
    CUSP_FORM_LEVEL_ONE_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let QEXP1_EISNORM = prove
 (`!k. 4 <= k /\ EVEN k ==> qexp1 (eisenstein_e k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `1`] THEN
  ASM_SIMP_TAC[GAMMA0_1; EISNORM_MODULAR_FORM]);;

let SERRE_EISNORM_4 = prove
 (`!z. z IN upper_halfplane
  ==> serre 4 (eisenstein_e 4) z = --(Cx(&1) / Cx(&3)) * eisenstein_e 6 z`,
  MP_TAC(SPECL [`6`; `serre 4 (eisenstein_e 4)`] LEVEL_ONE_SMALL_EISNORM) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`4`; `eisenstein_e 4`] SERRE_MODULAR_FORM) THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[EISNORM_MODULAR_FORM; ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `eisenstein_e 4`] SERRE_QEXP1) THEN
  SIMP_TAC[QEXP1_EISNORM; QCOEFF_EISNORM; ARITH] THEN DISCH_TAC THEN
  REWRITE_TAC[NUMSEG_SING; VSUM_SING; e2coeff; SUB_REFL; EISNCOEFF_4_8] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
                       MP_TAC(SPEC `z:complex` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let RAMANUJAN_E4 = prove
 (`!z. z IN upper_halfplane
       ==> Cx(&3) * qderiv (eisenstein_e 4) z =
           mf_e2 z * eisenstein_e 4 z - eisenstein_e 6 z`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `z:complex` SERRE_EISNORM_4) THEN
  ASM_REWRITE_TAC[serre] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Divisor-sum convolutions from Ramanujan's equations.                      *)
(* ------------------------------------------------------------------------- *)

let VSUM_CONV_ENDS = prove
 (`!(a:num->complex) b n.
        1 <= n
        ==> vsum (0..n) (\i. a i * b (n - i)) =
            a 0 * b n + a n * b 0 + vsum (1..n-1) (\i. a i * b (n - i))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; ARITH_RULE `1 <= n ==> 0 < n`] THEN
  REWRITE_TAC[SUB_0; SUB_REFL] THEN CONV_TAC COMPLEX_RING);;
the_interface := mf_ramanujanode_saved_interface;;
