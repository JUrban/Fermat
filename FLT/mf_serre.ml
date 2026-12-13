(* ========================================================================= *)
(* The derivative D = q d/dq = (1/(2 pi i)) d/dz and the Serre derivative on *)
(* level one (the first half of Ramanujan's differential equations for E2,   *)
(* E4, E6). With qderiv f z = f'(z)/(2 pi i) and                             *)
(* serre k f = qderiv f - (k/12) E2 f:                                       *)
(*   qcoefficient (qderiv f) n = n a_n                    (QEXP1_QDERIV)     *)
(*   modular_form k (group_carrier modular_group) f                          *)
(*   ==> modular_form (k+2) (group_carrier modular_group) (serre k f)        *)
(*                                                  (SERRE_MODULAR_FORM)     *)
(*   12 D E2 - E2^2 is in M_4(SL2(Z))                (E2_QDERIV_MODULAR)     *)
(* with the coefficients of serre k f (SERRE_QEXP1) and of 12 D E2 - E2^2    *)
(* (E2_QDERIV_QEXP1).                                                        *)
(*                                                                           *)
(* The q-expansion. If f = sum a_n q^n on the upper half-plane,              *)
(* then f = P o q with                                                       *)
(* P(w) = sum a_n w^n on the unit disc (POWER_SERIES_AND_DERIVATIVE), so     *)
(* f'(z) = 2 pi i q P'(q) and D f = sum n a_n q^n (QDERIV_SUMS).             *)
(*                                                                           *)
(* The transformation law. If g(Aw) = (cw + d)^m g(w) + h(w) on the upper    *)
(* half-plane for A in                                                       *)
(* SL2(Z), then differentiating, with (Aw)' = (cw + d)^-2                    *)
(* (HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR of Modular/modular_action.ml),  *)
(*   g'(Az) = (cz+d)^(m+2) g'(z) + m c (cz+d)^(m+1) g(z) + (cz+d)^2 h'(z)    *)
(* (DERIVATIVE_SLASH_GEN). For a modular form h = 0                          *)
(* (DERIVATIVE_SLASH_INVARIANT); for E2,                                     *)
(* E2(Az) = (cz + d)^2 E2(z) - (6 i/pi) c (cz + d) (E2_TRANSFORM) gives      *)
(* E2_DERIVATIVE_TRANSFORM. In serre k f the term k c (cz + d)^(k+1)         *)
(* f/(2 pi i) from f' cancels the one from E2, since                         *)
(* 1/(2 pi i) + i/(2 pi) = 0 (SERRE_SLASH); in 12 D E2 - E2^2 the terms in c *)
(* and c^2 cancel in the same way.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 14 theorems of this file are kept.  *)

needs "FLT/mf_poincare.ml";;
let mf_serre_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* D = (1/(2 pi i)) d/dz on q-expansions, and the Serre derivative.          *)
(* ------------------------------------------------------------------------- *)

let qderiv = new_definition
 `qderiv f z = complex_derivative f z / (Cx(&2) * Cx pi * ii)`;;

let serre = new_definition
 `serre k f z = qderiv f z - Cx(&k) / Cx(&12) * mf_e2 z * f z`;;

let QDERIV_SUMS = prove
 (`!f z. qexp1 f /\ z IN upper_halfplane
         ==> ((\n. (Cx(&n) * qcoefficient (&1) f n) * nome (&1) z pow n) sums
              qderiv f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\n. qcoefficient (&1) f n * nome (&1) w pow n) sums f w)
            (from 0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[qexp1]; ALL_TAC] THEN
  ABBREV_TAC `q0 = nome (&1) z` THEN
  SUBGOAL_THEN `norm(q0:complex) < &1` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN ASM_SIMP_TAC[NORM_QNOME_1_LT]; ALL_TAC] THEN
  ABBREV_TAC `r = (norm(q0:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(q0:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`from 0`; `qcoefficient (&1) f`; `r:real`; `Cx(&0)`]
    POWER_SERIES_AND_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`]
      QSERIES_SUMS_BALL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(MP_TAC o SPEC `Cx r`) THEN
    REWRITE_TAC[IN_BALL_CX0; COMPLEX_NORM_CX] THEN ANTS_TAC THENL
     [MP_TAC(ISPEC `q0:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      MESON_TAC[summable]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO; IN_BALL_CX0] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f has_complex_derivative
     (g':complex->complex) q0 * (Cx(&2) * Cx pi * ii * q0)) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `(g:complex->complex) o (\w. nome (&1) w)` THEN
    EXISTS_TAC `upper_halfplane INTER {w | norm(nome (&1) w) < r}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_UPPER_HALFPLANE; OPEN_QNOME_1_LT];
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM];
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`\n. qcoefficient (&1) f n * nome (&1) w pow n`; `from 0`] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [EXPAND_TAC "q0" THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_QNOME_1];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qderiv f z = q0 * (g':complex->complex) q0` SUBST1_TAC THENL
   [REWRITE_TAC[qderiv] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    MP_TAC PI_NZ THEN MP_TAC II_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q0:complex` o MATCH_MP SERIES_COMPLEX_LMUL o
             CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    MATCH_MP (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`)) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC COMPLEX_RING);;

let QEXP1_QDERIV = prove
 (`!f. qexp1 f
       ==> qexp1 (qderiv f) /\
           qcoefficient (&1) (qderiv f) = \n. Cx(&n) * qcoefficient (&1) f n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (qderiv f) =
      \n. Cx(&n) * qcoefficient (&1) f n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    ASM_SIMP_TAC[QDERIV_SUMS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[qexp1] THEN ASM_SIMP_TAC[QDERIV_SUMS]);;

let HOLOMORPHIC_ON_QDERIV = prove
 (`!f. f holomorphic_on upper_halfplane
  ==> qderiv f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qderiv f =
    \z. inv(Cx(&2) * Cx pi * ii) * complex_derivative f z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; qderiv] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives and the action of SL2(Z).                                     *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_JFAC = prove
 (`!A z. ((\w. automorphy_factor A w) has_complex_derivative
          Cx(real_of_int(A$2$1))) (at z)`,
  REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

let DERIVATIVE_SLASH_GEN = prove
 (`!m A g h h' z.
        A IN group_carrier modular_group /\ g holomorphic_on upper_halfplane /\
            z IN upper_halfplane /\
        (h has_complex_derivative h') (at z) /\
        (!w. w IN upper_halfplane
         ==> g(fractional_linear A w) =
             automorphy_factor A w pow m * g w + h w)
        ==> complex_derivative g (fractional_linear A z) =
            automorphy_factor A z pow (m + 2) * complex_derivative g z +
            Cx(&m) * Cx(real_of_int(A$2$1)) *
                automorphy_factor A z pow (m + 1) * g z +
            automorphy_factor A z pow 2 * h'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN upper_halfplane
       ==> (g has_complex_derivative complex_derivative g u) (at u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0)) /\
      ring_matrix_det integer_ring A = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[JFAC_NONZERO_UHP] THEN
    UNDISCH_TAC `A IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\w. g(fractional_linear A w)) has_complex_derivative
     complex_derivative g (fractional_linear A z) *
         inv(automorphy_factor A z pow 2)) (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fractional_linear A`; `g:complex->complex`;
                   `Cx(real_of_int(ring_matrix_det integer_ring A)) /
                       automorphy_factor A z pow 2`;
                   `complex_derivative g (fractional_linear A z)`; `z:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR;
                 FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; o_DEF] THEN
    REWRITE_TAC[int_of_num_th; complex_div; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\w. automorphy_factor A w pow m * g w + h w) has_complex_derivative
     (automorphy_factor A z pow m * complex_derivative g z +
      (Cx(&m) * automorphy_factor A z pow (m - 1) * Cx(real_of_int(A$2$1))) *
          g z) +
     h') (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\w. automorphy_factor A w pow m`;
                   `Cx(&m) * automorphy_factor A z pow (m - 1) *
                       Cx(real_of_int(A$2$1))`;
                   `g:complex->complex`; `complex_derivative g z`;
                   `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
           [`\w. automorphy_factor A w`; `Cx(real_of_int((A:mat2)$2$1))`;
            `z:complex`;
                   `m:num`] HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_JFAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative g (fractional_linear A z) *
       inv(automorphy_factor A z pow 2) =
    (automorphy_factor A z pow m * complex_derivative g z +
     (Cx(&m) * automorphy_factor A z pow (m - 1) * Cx(real_of_int(A$2$1))) *
         g z) +
    h'`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\w. (g:complex->complex)(fractional_linear A w)`; `z:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\w. automorphy_factor A w pow m * (g:complex->complex) w +
      (h:complex->complex) w`;
      `upper_halfplane`] THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor A z = Cx(&0))` THEN
  SUBGOAL_THEN
   `Cx(&m) * automorphy_factor A z pow (m - 1) * automorphy_factor A z =
       Cx(&m) * automorphy_factor A z pow m`
  MP_TAC THENL
   [STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; SUC_SUB1; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  SPEC_TAC(`complex_derivative g (fractional_linear A z)`,`x:complex`) THEN
  SPEC_TAC(`complex_derivative g z`,`y:complex`) THEN
  SPEC_TAC(`automorphy_factor A z pow (m - 1)`,`p1:complex`) THEN
  SPEC_TAC(`automorphy_factor A z pow m`,`p:complex`) THEN
  SPEC_TAC(`automorphy_factor A z`,`j:complex`) THEN CONV_TAC COMPLEX_FIELD);;

let DERIVATIVE_SLASH_INVARIANT = prove
 (`!k A f z.
        A IN group_carrier modular_group /\ f holomorphic_on upper_halfplane /\
        (!w. w IN upper_halfplane ==> modular_slash (&k) A f w = f w) /\
            z IN upper_halfplane
        ==> complex_derivative f (fractional_linear A z) =
            automorphy_factor A z pow (k + 2) * complex_derivative f z +
            Cx(&k) * Cx(real_of_int(A$2$1)) *
                automorphy_factor A z pow (k + 1) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `A:mat2`; `f:complex->complex`; `\w:complex. Cx(&0)`;
                 `Cx(&0)`; `z:complex`] DERIVATIVE_SLASH_GEN) THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST; COMPLEX_ADD_RID;
              COMPLEX_MUL_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
  ASM_REWRITE_TAC[SLASH_APPLY] THEN
  SUBGOAL_THEN `~(automorphy_factor A w pow k = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; JFAC_NONZERO_UHP; SL2Z_DET_POS];
    ALL_TAC] THEN
  SPEC_TAC(`automorphy_factor A w pow k`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Serre derivative maps M_k to M_(k+2); 12 D E2 - E2^2 is in M_4.       *)
(* ------------------------------------------------------------------------- *)

let QEXP1_E2 = prove
 (`qexp1 mf_e2`,
  REWRITE_TAC[qexp1; QCOEFF_E2; E2_QEXPANSION]);;

let SERRE_SLASH = prove
 (`!k A f z.
        A IN group_carrier modular_group /\ f holomorphic_on upper_halfplane /\
        (!w. w IN upper_halfplane ==> modular_slash (&k) A f w = f w) /\
            z IN upper_halfplane
        ==> modular_slash (&(k + 2)) A (serre k f) z = serre k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[JFAC_NONZERO_UHP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `f(fractional_linear A z) =
      automorphy_factor A z pow k * f z` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[SLASH_APPLY] THEN
    UNDISCH_TAC `~(automorphy_factor A z pow k = Cx(&0))` THEN
    SPEC_TAC(`automorphy_factor A z pow k`,`p:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_APPLY; serre; qderiv] THEN
  ASM_SIMP_TAC[DERIVATIVE_SLASH_INVARIANT; E2_TRANSFORM] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC II_NZ THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  UNDISCH_TAC `~(automorphy_factor A z = Cx(&0))` THEN
  UNDISCH_TAC `~(automorphy_factor A z pow k = Cx(&0))` THEN
  SPEC_TAC(`complex_derivative f z`,`y:complex`) THEN
  SPEC_TAC(`(f:complex->complex) z`,`x:complex`) THEN
  SPEC_TAC(`mf_e2 z`,`e:complex`) THEN
  SPEC_TAC(`automorphy_factor A z pow k`,`p:complex`) THEN
  SPEC_TAC(`automorphy_factor A z`,`j:complex`) THEN
  SPEC_TAC(`Cx(real_of_int((A:mat2)$2$1))`,`c:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let SERRE_QEXP1 = prove
 (`!k f. qexp1 f
         ==> qexp1 (serre k f) /\
             qcoefficient (&1) (serre k f) =
             \n. Cx(&n) * qcoefficient (&1) f n -
                 Cx(&k) / Cx(&12) *
                 vsum (0..n) (\i. e2coeff i * qcoefficient (&1) f (n - i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> Cx(&1) * qderiv f z + --(Cx(&k) / Cx(&12)) * (mf_e2 z * f z) =
            serre k f z`
  ASSUME_TAC THENL
   [REWRITE_TAC[serre] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\z. Cx(&1) * qderiv f z + --(Cx(&k) / Cx(&12)) * (mf_e2 z * f z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_LINEAR THEN
    ASM_SIMP_TAC[QEXP1_QDERIV; QEXP1_MUL; QEXP1_E2; ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP1_UHP_TRANSFER THEN
    EXISTS_TAC
     `\z. Cx(&1) * qderiv f z + --(Cx(&k) / Cx(&12)) * (mf_e2 z * f z)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `qcoefficient (&1)
      (\z. Cx(&1) * qderiv f z + --(Cx(&k) / Cx(&12)) * (mf_e2 z * f z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFF_QEXP1_LINEAR; QEXP1_QDERIV; QEXP1_MUL; QEXP1_E2;
               QCOEFF_E2; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let SERRE_MODULAR_FORM = prove
 (`!k f. modular_form k (group_carrier modular_group) f
  ==> modular_form (k + 2) (group_carrier modular_group) (serre k f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`k:num`; `1`] THEN
    ASM_REWRITE_TAC[GAMMA0_1];
    ALL_TAC] THEN
  UNDISCH_TAC `modular_form k (group_carrier modular_group) f` THEN
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `serre k f = \z. qderiv f z - Cx(&k) / Cx(&12) * mf_e2 z * f z`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; serre]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_QDERIV; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_E2; ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERRE_SLASH THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC QEXPANSION_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&1`; `qcoefficient (&1) (serre k f)`] THEN
    REWRITE_TAC[REAL_LT_01] THEN
    MP_TAC(SPECL [`k:num`; `f:complex->complex`] SERRE_QEXP1) THEN
    ASM_SIMP_TAC[qexp1]]);;
the_interface := mf_serre_saved_interface;;
