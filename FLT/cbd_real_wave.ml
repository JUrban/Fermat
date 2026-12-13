(* ========================================================================= *)
(* The wave operator on bi-U(2)-invariant test functions on GL2(C)           *)
(* (Langlands-Tunnell, the place C over R).                                  *)
(*                                                                           *)
(* cbd_real_wave c ph (cbd_real_defs.ml) is the bi-U(2)-invariant test       *)
(* function whose twisted split transform is the sum of the two translates   *)
(*   tST ph (a1 * exp c) (a2 * exp(--c)) + tST ph (a1 * exp(--c)) (a2 * exp  *)
(*   c)                                                                      *)
(* of that of ph. Main theorems:                                             *)
(*   CR_WAVE_CLASS        it exists (CR_TWISTED_SPLIT_RANGE) and has these   *)
(*                        properties;                                        *)
(*   CR_WAVE_LINEAR       it is linear in ph;                                *)
(*   CR_WAVE_COMPOSE      W_c W_c' = W_(c+c') + W_(c-c');                    *)
(*   CR_WAVE_CASIMIR      it commutes with local_casimir_hol;                *)
(*   CR_WAVE_CONVOLUTION  W_c (ph * ps) = (W_c ph) * ps = ph * (W_c ps) for  *)
(*                        the convolution of a Haar measure of GL2(C);       *)
(*   CR_BC_WAVE           the split transform of cbd_real_bc m (W_c ph) is   *)
(*                        the sum of the two translates of that of           *)
(*                        cbd_real_bc m ph.                                  *)
(* All identities between functions come from CR_TWISTED_SPLIT_INJECTIVE     *)
(* (CR_TWISTED_SPLIT_EQ_IMP) and an identity between twisted split           *)
(* transforms: for the Casimir operator RT2_K5_IV_TWISTED_CASIMIR and the    *)
(* behaviour of torus_euler_sq on a sum of two coordinate                    *)
(* scalings of a smooth function (CR_TORUS_EULER_SQ_SCALE_SUM); for the      *)
(* convolution the statements CR_CONV_CLASS_C and                            *)
(* CR_TWISTED_SPLIT_CONVOLUTION of cbd_real_conv.ml and a change of          *)
(* variables on the positive diagonal torus (CR_TORUS_CONV_WAVE). CR_BC_WAVE *)
(* uses CR_BC_CLASS of cbd_real_abel.ml. A local lemma inside                *)
(* RT2_K5_V_SPLIT_HALF (archcasimirmatch.ml) is restated with its proof:     *)
(* CR_TORUS_EULER_SQ_LOCAL_QUADRANT.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 19 theorems of this file are kept.  *)

let cbd_real_wave_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_abel.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_conv.ml";;
type_invention_error := cbd_real_wave_saved_tie;;

let cbd_real_wave_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ---- general lemmas ---- *)

let LINEAR_SCALE_2 = prove
 (`!(e1:real) (e2:real).
     linear (\x:real^2. vector[x$1 * e1; x$2 * e2]:real^2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* The partial derivatives of a smooth function of two variables along the   *)
(* coordinate lines.                                                         *)
let SMOOTH_ON_PARTIAL_VECTOR_DERIVATIVES_2 = prove
 (`!G:real^2->complex.
     smooth_on (:real^2) G
     ==> (!b1 b2. ((\t:real^1. G(vector[drop t; b2])) has_vector_derivative
                   higher_partial [1] G (vector[b1; b2])) (at (lift b1))) /\
         (!b1 b2. ((\t:real^1. G(vector[b1; drop t])) has_vector_derivative
                   higher_partial [2] G (vector[b1; b2])) (at (lift b2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^2. (G:real^2->complex) differentiable (at x)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(s:real) (b:real). vector[&0; b] + s % basis 1 = vector[s; b]:real^2) /\
    (!(s:real) (b:real). vector[b; &0] + s % basis 2 = vector[b; s]:real^2)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; VECTOR_2; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MP_TAC(ISPECL [`G:real^2->complex`; `vector[&0; b2]:real^2`; `1`;
                   `lift b1`] HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL);
    MP_TAC(ISPECL [`G:real^2->complex`; `vector[b1; &0]:real^2`; `2`;
                   `lift b2`] HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL)] THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Scaling the two coordinates by e1, e2 with e1 * e2 = 1 keeps integrals    *)
(* over the open quadrant.                                                   *)
let INTEGRAL_QUADRANT_SCALE = prove
 (`!(ff:real^2->complex) (e1:real) (e2:real).
     &0 < e1 /\ &0 < e2 /\ e1 * e2 = &1 /\
     ff absolutely_integrable_on {b:real^2 | &0 < b$1 /\ &0 < b$2}
     ==> (\b. ff(vector[b$1 * e1; b$2 * e2])) absolutely_integrable_on
         {b:real^2 | &0 < b$1 /\ &0 < b$2} /\
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
                  (\b. ff(vector[b$1 * e1; b$2 * e2])) =
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2} ff`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ff:real^2->complex`; `\b:real^2. vector[b$1 * e1; b$2 * e2]:real^2`;
    `{b:real^2 | &0 < b$1 /\ &0 < b$2}`;
    `integral {b:real^2 | &0 < b$1 /\ &0 < b$2} (ff:real^2->complex)`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  REWRITE_TAC[LINEAR_SCALE_2] THEN
  SUBGOAL_THEN
   `det(matrix(\b:real^2. vector[b$1 * e1; b$2 * e2]:real^2)) = &1`
  SUBST1_TAC THENL
   [REWRITE_TAC[DET_2] THEN
    SIMP_TAC[MATRIX_COMPONENT; DIMINDEX_2; ARITH; VECTOR_2;
             BASIS_COMPONENT] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\b:real^2. vector[b$1 * e1; b$2 * e2]:real^2)
          {b | &0 < b$1 /\ &0 < b$2} = {b:real^2 | &0 < b$1 /\ &0 < b$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:real^2` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[REAL_LT_MUL];
      STRIP_TAC THEN
      EXISTS_TAC `vector[(x:real^2)$1 / e1; x$2 / e2]:real^2` THEN
      REWRITE_TAC[VECTOR_2] THEN
      ASM_SIMP_TAC[REAL_LT_DIV; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                   REAL_DIV_RMUL; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; VECTOR_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Part II. The wave operator.                                               *)
(*                                                                           *)
(* A. Arithmetic of the two scalings.                                        *)
(* ------------------------------------------------------------------------- *)

let CR_EXP_SCALE_ARITH = prove
 (`!(c:real) (x:real) (y:real).
     (x * exp c) * (y * exp(--c)) = x * y /\
     (x * exp(--c)) * (y * exp c) = x * y /\
     (x * exp c) / (y * exp c) = x / y /\
     (x * exp(--c)) / (y * exp(--c)) = x / y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_EXP_NEG; REAL_INV_INV] THEN
  MP_TAC(SPEC `exp c` REAL_MUL_RINV) THEN REWRITE_TAC[REAL_EXP_NZ] THEN
  CONV_TAC REAL_RING);;

let CR_SCALE_INVERSE = prove
 (`!(c:real) (x:real^2).
     vector[(x$1 * exp c) * exp(--c); (x$2 * exp(--c)) * exp c] = x /\
     vector[(x$1 * exp(--c)) * exp c; (x$2 * exp c) * exp(--c)] = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; REAL_EXP_NEG] THEN
  MP_TAC(SPEC `exp c` REAL_MUL_RINV) THEN REWRITE_TAC[REAL_EXP_NZ] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* C. The convolution on the positive diagonal torus.                        *)
(* ------------------------------------------------------------------------- *)

(* ---- the convolution on the positive diagonal torus ---- *)

let CR_TORUS_KERNEL_CONTINUOUS = prove
 (`!(H2:real^2->complex) (A1:real) (A2:real).
     smooth_on (:real^2) H2
     ==> (\b:real^2. Cx(inv(b$1 * b$2)) * H2(vector[A1 / b$1; A2 / b$2]))
         continuous_on {b | &0 < b$1 /\ &0 < b$2}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ARL_SMOOTH_CONT THEN
  MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
  EXISTS_TAC
   `\a:real^2. Cx(exp(--(log(a$1))) * exp(--(log(a$2)))) *
               (H2:real^2->complex)
                 (vector[A1 * exp(--(log(a$1))); A2 * exp(--(log(a$2)))])` THEN
  REWRITE_TAC[CR_OPEN_QUADRANT] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:real^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG; real_div; REAL_INV_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\x:real^2. Cx(exp(--(x$1)) * exp(--(x$2))) *
               (H2:real^2->complex)
                 (vector[A1 * exp(--(x$1)); A2 * exp(--(x$2))])`
   SMOOTH_ON_COMPOSE_LOG_LOG) THEN
  REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
  MP_TAC(ISPECL
   [`\x:real^2. lift(exp(--(x$1)) * exp(--(x$2)))`;
    `\x:real^2. (H2:real^2->complex)
                  (vector[A1 * exp(--(x$1)); A2 * exp(--(x$2))])`]
   SMOOTH_ON_DROP_MUL_UNIV) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SMOOTH_ON_LIFT_UNIV_TAC;
    MP_TAC(ISPECL
     [`\x:real^2. vector[A1 * exp(--(x$1)); A2 * exp(--(x$2))]:real^2`;
      `H2:real^2->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN CONJ_TAC THEN
    SMOOTH_ON_LIFT_UNIV_TAC]);;

let CR_TORUS_CONV_INTEGRABLE = prove
 (`!(H1:real^2->complex) (H2:real^2->complex) (A1:real) (A2:real)
    (e:real) (R:real).
     H1 continuous_on (:real^2) /\ smooth_on (:real^2) H2 /\ &0 < e /\
     (!x. ~(e <= x$1 /\ x$1 <= R /\ e <= x$2 /\ x$2 <= R)
          ==> H1 x = Cx(&0))
     ==> (\b:real^2. Cx(inv(b$1 * b$2)) * H1 b *
                     H2(vector[A1 / b$1; A2 / b$2]))
         absolutely_integrable_on {b | &0 < b$1 /\ &0 < b$2}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`vector[e; e]:real^2`; `vector[R; R]:real^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN REWRITE_TAC[CR_OPEN_QUADRANT];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{b:real^2 | &0 < b$1 /\ &0 < b$2}` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2;
                  IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(\b:real^2. Cx(inv(b$1 * b$2)) * (H1:real^2->complex) b *
                  H2(vector[A1 / b$1; A2 / b$2])) =
      (\b. H1 b * (Cx(inv(b$1 * b$2)) *
                   (H2:real^2->complex)(vector[A1 / b$1; A2 / b$2])))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      MATCH_MP_TAC CR_TORUS_KERNEL_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:real^2` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(H1:real^2->complex) x = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let CR_TORUS_CONV_WAVE = prove
 (`!(h1:real->real->complex) (h2:real->real->complex)
    (w1:real->real->complex) (w2:real->real->complex)
    (c:real) (a1:real) (a2:real).
     smooth_on (:real^2) (\x:real^2. h1 (x$1) (x$2)) /\
     (?e R. &0 < e /\
            !x:real^2. ~(e <= x$1 /\ x$1 <= R /\ e <= x$2 /\ x$2 <= R)
                       ==> h1 (x$1) (x$2) = Cx(&0)) /\
     smooth_on (:real^2) (\x:real^2. h2 (x$1) (x$2)) /\
     (!b1 b2. &0 < b1 /\ &0 < b2
              ==> w1 b1 b2 = h1 (b1 * exp c) (b2 * exp(--c)) +
                             h1 (b1 * exp(--c)) (b2 * exp c)) /\
     (!b1 b2. &0 < b1 /\ &0 < b2
              ==> w2 b1 b2 = h2 (b1 * exp c) (b2 * exp(--c)) +
                             h2 (b1 * exp(--c)) (b2 * exp c)) /\
     &0 < a1 /\ &0 < a2
     ==> integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * w1 (b$1) (b$2) *
                h2 (a1 / b$1) (a2 / b$2)) =
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * h1 (b$1) (b$2) *
                h2 ((a1 * exp c) / b$1) ((a2 * exp(--c)) / b$2)) +
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * h1 (b$1) (b$2) *
                h2 ((a1 * exp(--c)) / b$1) ((a2 * exp c) / b$2)) /\
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * h1 (b$1) (b$2) *
                w2 (a1 / b$1) (a2 / b$2)) =
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * h1 (b$1) (b$2) *
                h2 ((a1 * exp c) / b$1) ((a2 * exp(--c)) / b$2)) +
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) * h1 (b$1) (b$2) *
                h2 ((a1 * exp(--c)) / b$1) ((a2 * exp c) / b$2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `R:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box"))))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "w1")
         (CONJUNCTS_THEN2 (LABEL_TAC "w2") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!(A1:real) (A2:real).
       (\b:real^2. Cx(inv(b$1 * b$2)) * (h1:real->real->complex) (b$1) (b$2) *
                   (h2:real->real->complex) (A1 / b$1) (A2 / b$2))
       absolutely_integrable_on {b:real^2 | &0 < b$1 /\ &0 < b$2}`
  (LABEL_TAC "int") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`\x:real^2. (h1:real->real->complex) (x$1) (x$2)`;
      `\x:real^2. (h2:real->real->complex) (x$1) (x$2)`;
      `A1:real`; `A2:real`; `e:real`; `R:real`]
     CR_TORUS_CONV_INTEGRABLE) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ARL_SMOOTH_CONT];
    ALL_TAC] THEN
  ABBREV_TAC
   `F1 = \b:real^2. Cx(inv(b$1 * b$2)) *
           (h1:real->real->complex) (b$1) (b$2) *
           (h2:real->real->complex) ((a1 * exp c) / b$1)
                                    ((a2 * exp(--c)) / b$2)` THEN
  ABBREV_TAC
   `F2 = \b:real^2. Cx(inv(b$1 * b$2)) *
           (h1:real->real->complex) (b$1) (b$2) *
           (h2:real->real->complex) ((a1 * exp(--c)) / b$1)
                                    ((a2 * exp c) / b$2)` THEN
  SUBGOAL_THEN
   `(F1:real^2->complex) absolutely_integrable_on
      {b:real^2 | &0 < b$1 /\ &0 < b$2} /\
    (F2:real^2->complex) absolutely_integrable_on
      {b:real^2 | &0 < b$1 /\ &0 < b$2}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN
    USE_THEN "int" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`F1:real^2->complex`; `exp c`; `exp(--c)`]
      INTEGRAL_QUADRANT_SCALE) THEN
    MP_TAC(ISPECL [`F2:real^2->complex`; `exp(--c)`; `exp c`]
      INTEGRAL_QUADRANT_SCALE) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; GSYM REAL_EXP_ADD; REAL_ADD_RINV;
                    REAL_ADD_LINV; REAL_EXP_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `b:real^2` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN REWRITE_TAC[VECTOR_2] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[CR_EXP_SCALE_ARITH] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `b:real^2` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[REAL_ARITH `a / b * e = (a * e) / b`] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* D. The wave operator.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ---- the wave operator ---- *)

let CR_TWISTED_SPLIT_EQ_IMP = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2
                   ==> twisted_split_transform ph a1 a2 =
                       twisted_split_transform ps a1 a2)
     ==> ph = ps`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:complex^2^2` THEN
  MP_TAC(ISPEC
   `\x:complex^2^2. Cx(&1) * (ph:complex^2^2->complex) x +
                    --Cx(&1) * ps x` CR_TWISTED_SPLIT_INJECTIVE) THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
               CR_U2_BI_INVARIANT_LINEAR_COMBINATION;
               CR_TWISTED_SPLIT_LINEAR; CR_U2_IMP_SU2_BI_INVARIANT] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(MP_TAC o SPEC `x:complex^2^2`) THEN CONV_TAC COMPLEX_RING]);;

let CR_WAVE_EXISTS = prove
 (`!(c:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> ?ps:complex^2^2->complex.
           smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
           (!a1 a2:real. &0 < a1 /\ &0 < a2
              ==> twisted_split_transform ps a1 a2 =
                  twisted_split_transform ph (a1 * exp c) (a2 * exp(--c)) +
                  twisted_split_transform ph (a1 * exp(--c)) (a2 * exp c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\(a1:real) (a2:real).
       twisted_split_transform (ph:complex^2^2->complex)
         (a1 * exp c) (a2 * exp(--c)) +
       twisted_split_transform ph (a1 * exp(--c)) (a2 * exp c)`
   CR_TWISTED_SPLIT_RANGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_REGULAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:real^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "kpos") (LABEL_TAC "van"))))
     (LABEL_TAC "sym"))) THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "sym" (K ALL_TAC) THEN
    MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x:real^2. twisted_split_transform (ph:complex^2^2->complex)
                      (x$1) (x$2)`;
        `\x:real^2. vector[x$1 * exp c; x$2 * exp(--c)]:real^2`;
        `vec 0:real^2`] SMOOTH_ON_COMPOSE_AFFINE_UNIV);
      MP_TAC(ISPECL
       [`\x:real^2. twisted_split_transform (ph:complex^2^2->complex)
                      (x$1) (x$2)`;
        `\x:real^2. vector[x$1 * exp(--c); x$2 * exp c]:real^2`;
        `vec 0:real^2`] SMOOTH_ON_COMPOSE_AFFINE_UNIV)] THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID; VECTOR_2; LINEAR_SCALE_2];
    REMOVE_THEN "sym" (K ALL_TAC) THEN
    EXISTS_TAC
     `IMAGE (\x:real^2. vector[x$1 * exp(--c); x$2 * exp c]:real^2) k UNION
      IMAGE (\x:real^2. vector[x$1 * exp c; x$2 * exp(--c)]:real^2) k` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_UNION THEN CONJ_TAC THEN
      MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN
      ASM_REWRITE_TAC[LINEAR_SCALE_2];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LT];
      X_GEN_TAC `x:real^2` THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; DE_MORGAN_THM; NOT_EXISTS_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THEN
      SUBGOAL_THEN
       `twisted_split_transform (ph:complex^2^2->complex)
          ((x:real^2)$1 * exp c) (x$2 * exp(--c)) = Cx(&0) /\
        twisted_split_transform ph (x$1 * exp(--c)) (x$2 * exp c) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      CONJ_TAC THENL
       [USE_THEN "van" (MP_TAC o SPEC
         `vector[(x:real^2)$1 * exp c; x$2 * exp(--c)]:real^2`) THEN
        REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
        REMOVE_THEN "n1" (MP_TAC o SPEC
         `vector[(x:real^2)$1 * exp c; x$2 * exp(--c)]:real^2`) THEN
        ASM_REWRITE_TAC[VECTOR_2; CR_SCALE_INVERSE];
        USE_THEN "van" (MP_TAC o SPEC
         `vector[(x:real^2)$1 * exp(--c); x$2 * exp c]:real^2`) THEN
        REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
        REMOVE_THEN "n2" (MP_TAC o SPEC
         `vector[(x:real^2)$1 * exp(--c); x$2 * exp c]:real^2`) THEN
        ASM_REWRITE_TAC[VECTOR_2; CR_SCALE_INVERSE]]];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN
    BINOP_TAC THEN USE_THEN "sym" MATCH_ACCEPT_TAC]);;

let CR_WAVE_CLASS = prove
 (`!(c:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c (cbd_real_wave c ph) /\
         cbd_real_u2_bi_invariant (cbd_real_wave c ph) /\
         (!a1 a2:real. &0 < a1 /\ &0 < a2
            ==> twisted_split_transform (cbd_real_wave c ph) a1 a2 =
                twisted_split_transform ph (a1 * exp c) (a2 * exp(--c)) +
                twisted_split_transform ph (a1 * exp(--c)) (a2 * exp c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `c:real` CR_WAVE_EXISTS)) THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[cbd_real_wave]);;

let CR_WAVE_LINEAR = prove
 (`!(c:real) (ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (a:complex) (b:complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_wave c (\x. a * ph x + b * ps x) =
         (\x. a * cbd_real_wave c ph x + b * cbd_real_wave c ps x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  MP_TAC(SPECL [`c:real`; `ps:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  MP_TAC(SPECL
   [`c:real`; `\x:complex^2^2. a * (ph:complex^2^2->complex) x + b * ps x`]
   CR_WAVE_CLASS) THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
               CR_U2_BI_INVARIANT_LINEAR_COMBINATION] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_TWISTED_SPLIT_EQ_IMP THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
               CR_U2_BI_INVARIANT_LINEAR_COMBINATION; ETA_AX] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CR_TWISTED_SPLIT_LINEAR; CR_U2_IMP_SU2_BI_INVARIANT;
               REAL_LT_MUL; REAL_EXP_POS_LT; ETA_AX] THEN
  CONV_TAC COMPLEX_RING);;

let CR_WAVE_COMPOSE = prove
 (`!(c:real) (c':real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> cbd_real_wave c (cbd_real_wave c' ph) =
         (\x. cbd_real_wave (c + c') ph x + cbd_real_wave (c - c') ph x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c':real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `cbd_real_wave c' (ph:complex^2^2->complex)`]
    CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c + c':real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c - c':real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:complex^2^2. cbd_real_wave (c + c') (ph:complex^2^2->complex) x +
                     cbd_real_wave (c - c') ph x) =
    (\x. Cx(&1) * cbd_real_wave (c + c') ph x +
         Cx(&1) * cbd_real_wave (c - c') ph x)`
  SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC CR_TWISTED_SPLIT_EQ_IMP THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
               CR_U2_BI_INVARIANT_LINEAR_COMBINATION; ETA_AX] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CR_TWISTED_SPLIT_LINEAR; CR_U2_IMP_SU2_BI_INVARIANT;
               REAL_LT_MUL; REAL_EXP_POS_LT; ETA_AX] THEN
  REWRITE_TAC[real_sub; REAL_NEG_ADD; REAL_NEG_NEG; REAL_EXP_ADD;
              REAL_MUL_ASSOC; COMPLEX_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

let CR_WAVE_CONVOLUTION = prove
 (`!(mu:(complex^2^2)measure_space) (c:real) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_wave c (cbd_real_gl2c_conv mu ph ps) =
         cbd_real_gl2c_conv mu (cbd_real_wave c ph) ps /\
         cbd_real_wave c (cbd_real_gl2c_conv mu ph ps) =
         cbd_real_gl2c_conv mu ph (cbd_real_wave c ps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
                `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wph"))) THEN
  MP_TAC(SPECL [`c:real`; `ps:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wps"))) THEN
  MP_TAC(SPECL [`c:real`;
                `cbd_real_gl2c_conv (mu:(complex^2^2)measure_space)
                   (ph:complex^2^2->complex) (ps:complex^2^2->complex)`]
    CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wconv"))) THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`;
                `cbd_real_wave c (ph:complex^2^2->complex)`;
                `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
                `cbd_real_wave c (ps:complex^2^2->complex)`]
    CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
                `ps:complex^2^2->complex`] CR_TWISTED_SPLIT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c0") THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`;
                `cbd_real_wave c (ph:complex^2^2->complex)`;
                `ps:complex^2^2->complex`] CR_TWISTED_SPLIT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c1") THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
                `cbd_real_wave c (ps:complex^2^2->complex)`]
    CR_TWISTED_SPLIT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c2") THEN
  SUBGOAL_THEN
   `!(a1:real) (a2:real).
      &0 < a1 /\ &0 < a2
      ==> integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform (cbd_real_wave c ph) (b$1) (b$2) *
                twisted_split_transform (ps:complex^2^2->complex)
                  (a1 / b$1) (a2 / b$2)) =
          integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform (ph:complex^2^2->complex)
                  (b$1) (b$2) *
                twisted_split_transform ps
                  ((a1 * exp c) / b$1) ((a2 * exp(--c)) / b$2)) +
          integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform ph (b$1) (b$2) *
                twisted_split_transform ps
                  ((a1 * exp(--c)) / b$1) ((a2 * exp c) / b$2)) /\
          integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform ph (b$1) (b$2) *
                twisted_split_transform (cbd_real_wave c ps)
                  (a1 / b$1) (a2 / b$2)) =
          integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform ph (b$1) (b$2) *
                twisted_split_transform ps
                  ((a1 * exp c) / b$1) ((a2 * exp(--c)) / b$2)) +
          integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform ph (b$1) (b$2) *
                twisted_split_transform ps
                  ((a1 * exp(--c)) / b$1) ((a2 * exp c) / b$2))`
  (LABEL_TAC "tc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`twisted_split_transform (ph:complex^2^2->complex)`;
      `twisted_split_transform (ps:complex^2^2->complex)`;
      `twisted_split_transform (cbd_real_wave c (ph:complex^2^2->complex))`;
      `twisted_split_transform (cbd_real_wave c (ps:complex^2^2->complex))`;
      `c:real`; `a1:real`; `a2:real`] CR_TORUS_CONV_WAVE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CR_TWISTED_SPLIT_SMOOTH; CR_TWISTED_SPLIT_BOX;
                 CR_U2_IMP_SU2_BI_INVARIANT];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CR_TWISTED_SPLIT_EQ_IMP THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB]);;

the_interface := cbd_real_wave_saved_interface;;
