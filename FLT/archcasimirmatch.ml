(* ========================================================================= *)
(* Archimedean Casimir matching for GL2: for a smooth compactly supported f0 *)
(* + f1 on GL2(R) of SO(2) bi-weights 0 and 1 whose split and elliptic       *)
(* transforms match those of a smooth compactly supported SU(2)              *)
(* bi-invariant w on GL2(C), the transforms of the Casimir eigen-defects of  *)
(* f0 + f1 and of w (eigenvalue                                              *)
(* lam) match again: the split side through the linearity shifts of the      *)
(* Casimir formulas for the split transforms, the elliptic side through the  *)
(* discrete-series pairing and the Chebyshev U_k integrals on (0,pi).        *)
(*                                                                           *)
(* The helpers of archcasimir.ml and archpairing.ml are used as their        *)
(* top-level theorems.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/paramintegral.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/archgl2.ml";;
needs "FLT/archcasimir.ml";;
needs "FLT/archpairing.ml";;

let SMOOTH_COMPACT_GL2R_ADD =
  let OPEN_GL2R_COORDS = prove
   (`open {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`,
    REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
    MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                   `(:real^1) DIFF {vec 0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; GSYM DROP_EQ; DROP_VEC; LIFT_DROP]
      THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
    GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH]) in
  prove
   (`!(F0:real^2^2->complex) (F1:real^2^2->complex).
       smooth_compact_gl2r F0 /\ smooth_compact_gl2r F1
       ==> smooth_compact_gl2r (\g. F0 g + F1 g)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k0:real^4->bool`))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:real^4->bool`))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_ADD THEN ASM_REWRITE_TAC[OPEN_GL2R_COORDS];
      EXISTS_TAC `(k0:real^4->bool) UNION k1` THEN
      ASM_SIMP_TAC[COMPACT_UNION; IN_UNION] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(F0:real^2^2->complex)(ring_mat2 ((x:real^4)$1) (x$2) (x$3) (x$4)) =
                    Cx(&0) /\
                    (F1:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4)) =
                    Cx(&0)` (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      ASM_SMT_TAC[]]);;

let SO2_BI_WEIGHT_CONJ_INVARIANT = prove
 (`!(m:num) (F:real^2^2->complex). so2_bi_weight m F ==> so2_conj_invariant F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight; so2_conj_invariant] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`t:real`; `g:real^2^2`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `--(t:real)`; `g:real^2^2`]) THEN
  REWRITE_TAC[SIN_NEG; COS_NEG; REAL_NEG_NEG; REAL_ADD_RINV; REAL_MUL_RZERO;
              COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID]);;

let MATCH_CASR_SMOOTH_COMPACT =
  let MATCH_LZ = prove
   (`!(G:real^4->complex) (k:real^4->bool) (y:real^4).
       closed k /\ (!x. ~(x IN k) ==> G x = Cx(&0)) /\ ~(y IN k)
       ==> frechet_derivative G (at y) = (\v. Cx(&0))`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    SUBGOAL_THEN `open((:real^4) DIFF k)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM closed]; ALL_TAC] THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^4`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\x:real^4. Cx(&0)`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^4` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[DIST_SYM];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_CONST]]) in
  let MATCH_FIELD2 = prove
   (`!(Q:real^4->complex) (a1:real) (a2:real) (a3:real) (a4:real)
      (p1:num) (p2:num) (p3:num) (p4:num) (b1:real) (b2:real) (b3:real)
      (b4:real) (q1:num) (q2:num) (q3:num) (q4:num).
       smooth_on (:real^4) Q /\ compact (closure {x | ~(Q x = Cx(&0))})
       ==> smooth_on (:real^4)
            (\y. frechet_derivative
                  (\z. frechet_derivative Q (at z)
                        (vector [a1 * z$p1; a2 * z$p2; a3 * z$p3; a4 * z$p4]))
                  (at y) (vector [b1 * y$q1; b2 * y$q2; b3 * y$q3; b4 *
                      y$q4]))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `p1:num`; `p2:num`; `p3:num`; `p4:num`]
           SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o SPECL
     [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
      `q1:num`; `q2:num`; `q3:num`; `q4:num`]) THEN
    REWRITE_TAC[]) in
    let SADD = prove
     (`!(f:real^4->complex) g. smooth_on (:real^4) f /\ smooth_on (:real^4) g
         ==> smooth_on (:real^4) (\x. f x + g x)`,
      SIMP_TAC[SMOOTH_ON_ADD; OPEN_UNIV]) in
    let SNEG = prove
     (`!(g:real^4->complex). smooth_on (:real^4) g
         ==> smooth_on (:real^4) (\x. --(g x))`,
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`g:real^4->complex`; `--Cx(&1)`]
        SMOOTH_ON_COMPLEX_LMUL_UNIV) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]) in
    let SSUB = prove
     (`!(f:real^4->complex) g. smooth_on (:real^4) f /\ smooth_on (:real^4) g
         ==> smooth_on (:real^4) (\x. f x - g x)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
      MATCH_MP_TAC SADD THEN ASM_SIMP_TAC[SNEG]) in
    let V4 = prove
     (`!y:real^4. vector[y$1; y$2; y$3; y$4] = y`,
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]) in
    prove
     (`!(h:real^2^2->complex) (lam:complex).
         smooth_compact_gl2r h
         ==> smooth_compact_gl2r (\g. local_casimir_real h g - lam * h g)`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[smooth_compact_gl2r]) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `smooth_on (:real^4)
          (\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4)))
        /\ compact (closure {x:real^4 | ~((\z:real^4. (h:real^2^2->complex)
                     (ring_mat2 (z$1) (z$2) (z$3) (z$4))) x = Cx(&0))})`
       (LABEL_TAC "g") THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:real^2^2->complex`;
        `\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
        `\z:real^4. frechet_derivative (\z:real^4. (h:real^2^2->complex)
            (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
           (vector [z$1; --(z$2); z$3; --(z$4)])`;
        `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
            (\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
                (z$4))) (at z)
           (vector [z$1; --(z$2); z$3; --(z$4)])) (at z)
           (vector [z$1; --(z$2); z$3; --(z$4)])`;
        `\z:real^4. frechet_derivative (\z:real^4. (h:real^2^2->complex)
            (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
           (vector [z$2; &0; z$4; &0])`;
        `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
            (\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
                (z$4))) (at z)
           (vector [z$2; &0; z$4; &0])) (at z)
           (vector [&0; z$1; &0; z$3])`]
        LOCAL_CASIMIR_REAL_RING_MAT2) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[smooth_compact_gl2r] THEN BETA_TAC THEN
                           REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        USE_THEN "g" (fun th -> MP_TAC(CONJ
          (MATCH_MP (ISPECL
            [`\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
                (z$4))`;
             `&1:real`; `-- &1:real`; `&1:real`; `-- &1:real`; `1`; `2`; `3`;
                 `4`;
             `&1:real`; `-- &1:real`; `&1:real`; `-- &1:real`; `1`; `2`; `3`;
                 `4`] MATCH_FIELD2) th)
          (MATCH_MP (ISPECL
            [`\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
                (z$4))`;
             `&1:real`; `&0:real`; `&1:real`; `&0:real`; `2`; `1`; `4`; `1`;
             `&0:real`; `&1:real`; `&0:real`; `&1:real`; `1`; `1`; `1`; `3`]
                 MATCH_FIELD2) th)))
                 THEN
        USE_THEN "g" (fun th -> MP_TAC(MATCH_MP (ISPECL
            [`\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
                (z$4))`;
             `&1:real`; `-- &1:real`; `&1:real`; `-- &1:real`; `1`; `2`; `3`;
                 `4`]
             SMOOTH_COMPACT_LINEAR_FIELD_4) th)) THEN
        REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO; V4] THEN
        REPEAT STRIP_TAC THEN
        REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC; MATCH_MP_TAC SSUB;
                      MATCH_MP_TAC SADD; MATCH_MP_TAC SNEG;
                      MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV]);
        EXISTS_TAC `k:real^4->bool` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:real^4` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `!y:real^4. ~(y IN k)
            ==> frechet_derivative (\z:real^4. (h:real^2^2->complex)
                  (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at y) = (\v. Cx(&0))`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC MATCH_LZ THEN
          EXISTS_TAC `k:real^4->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!(w:real^4->real^4) y:real^4. ~(y IN k)
            ==> frechet_derivative (\z. frechet_derivative (\z:real^4.
                  (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4)))
                  (at z) (w z)) (at y) = (\v. Cx(&0))`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC MATCH_LZ THEN
          EXISTS_TAC `k:real^4->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let MATCH_CASHOL_REGULAR =
  let MATCH_LZN = prove
   (`!(G:real^N->complex) (k:real^N->bool) (y:real^N).
       closed k /\ (!x. ~(x IN k) ==> G x = Cx(&0)) /\ ~(y IN k)
       ==> frechet_derivative G (at y) = (\v. Cx(&0))`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    SUBGOAL_THEN `open((:real^N) DIFF k)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM closed]; ALL_TAC] THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^N`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\x:real^N. Cx(&0)`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^N` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[DIST_SYM];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_DERIVATIVE_CONST]]) in
  let SADD = prove
   (`!(f:real^8->complex) g. smooth_on (:real^8) f /\ smooth_on (:real^8) g
       ==> smooth_on (:real^8) (\x. f x + g x)`,
    SIMP_TAC[SMOOTH_ON_ADD; OPEN_UNIV]) in
  let SNEG = prove
   (`!(g:real^8->complex). smooth_on (:real^8) g
       ==> smooth_on (:real^8) (\x. --(g x))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`g:real^8->complex`; `--Cx(&1)`]
      SMOOTH_ON_COMPLEX_LMUL_UNIV) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]) in
  let SSUB = prove
   (`!(f:real^8->complex) g. smooth_on (:real^8) f /\ smooth_on (:real^8) g
       ==> smooth_on (:real^8) (\x. f x - g x)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
    MATCH_MP_TAC SADD THEN ASM_SIMP_TAC[SNEG]) in

  prove
   (`!(w:complex^2^2->complex) (lam:complex).
       smooth_compact_gl2c w /\ su2_bi_invariant w
       ==> smooth_compact_gl2c (\g. local_casimir_hol w g - lam * w g) /\
           su2_bi_invariant (\g. local_casimir_hol w g - lam * w g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPEC `w:complex^2^2->complex`
        LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `su2_bi_invariant (w:complex^2^2->complex)` THEN
      REWRITE_TAC[su2_bi_invariant] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `linear (\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
         --(z$8)]:real^8) /\ linear (\z:real^8. vector[--(z$2); z$1; z$4;
             --(z$3); --(z$6); z$5; z$8; --(z$7)]:real^8) /\
      linear (\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8) /\
          linear (\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0;
              &0]:real^8) /\
      linear (\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8) /\
          linear (\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6);
              z$5]:real^8)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]
      THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[smooth_compact_gl2c]
      (ASSUME `smooth_compact_gl2c (w:complex^2^2->complex)`)) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2)
    THEN
    MP_TAC(ISPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))`; `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4);
                z$5; z$6; --(z$7); --(z$8)]:real^8`; `\z:real^8. vector[--(z$2);
                    z$1; z$4; --(z$3); --(z$6); z$5; z$8; --(z$7)]:real^8`]
      SMOOTH_COMPACT_HALF_WIRTINGER)) THEN
    MP_TAC(BETA_RULE(ISPECL [`\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))`; `\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8;
                &0; &0]:real^8`; `\z:real^8. vector[--(z$4); z$3; &0; &0;
                    --(z$8); z$7; &0; &0]:real^8`]
      SMOOTH_COMPACT_HALF_WIRTINGER)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$1; z$2; --(z$3); --(z$4); z$5;
                z$6; --(z$7); --(z$8)]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$2); z$1; z$4; --(z$3);
                --(z$6); z$5; z$8; --(z$7)]))`; `\z:real^8. vector[z$1; z$2;
                    --(z$3); --(z$4); z$5; z$6; --(z$7); --(z$8)]:real^8`;
                        `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3); --(z$6);
                            z$5; z$8; --(z$7)]:real^8`]
      SMOOTH_COMPACT_HALF_WIRTINGER)) THEN
    MP_TAC(BETA_RULE(ISPECL [`\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$3; z$4; &0; &0; z$7; z$8; &0;
                &0]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$4); z$3; &0; &0; --(z$8);
                z$7; &0; &0]))`; `\z:real^8. vector[&0; &0; z$1; z$2; &0; &0;
                    z$5; z$6]:real^8`; `\z:real^8. vector[&0; &0; --(z$2); z$1;
                        &0; &0; --(z$6); z$5]:real^8`]
      SMOOTH_COMPACT_HALF_WIRTINGER)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`w:complex^2^2->complex`; `\z:real^8.
        (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))`; `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$1; z$2; --(z$3); --(z$4); z$5;
                z$6; --(z$7); --(z$8)]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$2); z$1; z$4; --(z$3);
                --(z$6); z$5; z$8; --(z$7)]))`; `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$3; z$4; &0; &0; z$7; z$8; &0;
                &0]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$4); z$3; &0; &0; --(z$8);
                z$7; &0; &0]))`;
       `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
           --(z$8)]:real^8`; `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3);
               --(z$6); z$5; z$8; --(z$7)]:real^8`; `\z:real^8. vector[z$3; z$4;
                   &0; &0; z$7; z$8; &0; &0]:real^8`; `\z:real^8.
                       vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0;
                           &0]:real^8`; `\z:real^8. vector[&0; &0; z$1; z$2; &0;
                               &0; z$5; z$6]:real^8`; `\z:real^8. vector[&0; &0;
                                   --(z$2); z$1; &0; &0; --(z$6); z$5]:real^8`]
      LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[smooth_compact_gl2c] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
      REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC; MATCH_MP_TAC SSUB;
                    MATCH_MP_TAC SADD; MATCH_MP_TAC SNEG;
                    MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV]);
      EXISTS_TAC `k:real^8->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:real^8` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!y:real^8. ~(y IN k)
          ==> frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at y) = (\v. Cx(&0))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC MATCH_LZN THEN
        EXISTS_TAC `k:real^8->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y:real^8. ~(y IN k)
          ==> frechet_derivative (\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$1; z$2; --(z$3); --(z$4); z$5;
                z$6; --(z$7); --(z$8)]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$2); z$1; z$4; --(z$3);
                --(z$6); z$5; z$8; --(z$7)]))) (at y) = (\v. Cx(&0)) /\
              frechet_derivative (\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[z$3; z$4; &0; &0; z$7; z$8; &0;
                &0]) -
          ii * frechet_derivative (\z:real^8. (w:complex^2^2->complex)
           (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4)) (complex(z$5,z$6))
            (complex(z$7,z$8)))) (at z) (vector[--(z$4); z$3; &0; &0; --(z$8);
                z$7; &0; &0]))) (at y) = (\v. Cx(&0))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC MATCH_LZN THEN
        EXISTS_TAC `k:real^8->bool` THEN
        ASM_SIMP_TAC[COMPACT_IMP_CLOSED; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL] THEN
      CONV_TAC COMPLEX_RING]);;

let RT2_K5_V_SPLIT_HALF =
  let TORUS_EULER_SQ_LOCAL_QUADRANT = prove
   (`!(g:real->real->complex) (h:real->real->complex) (a1:real) (a2:real).
       (!b1 b2. &0 < b1 * a1 /\ &0 < b2 * a2 ==> g b1 b2 = h b1 b2) /\
       ~(a1 * a2 = &0)
       ==> torus_euler_sq g a1 a2 = torus_euler_sq h a1 a2`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `DD = \(q:real->real->complex) (b1:real) (b2:real).
       Cx b1 * vector_derivative (\t:real^1. q (drop t) b2) (at (lift b1)) -
       Cx b2 * vector_derivative (\t:real^1. q b1 (drop t)) (at (lift b2))` THEN
    SUBGOAL_THEN `!q:real->real->complex. torus_euler_sq q a1 a2 =
      (DD:(real->real->complex)->real->real->complex) (DD q) a1 a2`
      (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "DD" THEN REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (a1:real) * a1 /\ &0 < (a2:real) * a2` STRIP_ASSUME_TAC
    THENL
     [REWRITE_TAC[REAL_LT_SQUARE] THEN
      ASM_SMT_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(g:real->real->complex) (h:real->real->complex).
        (!b1 b2. &0 < b1 * a1 /\ &0 < b2 * a2 ==> g b1 b2 = h b1 b2)
        ==> (!b1 b2. &0 < b1 * a1 /\ &0 < b2 * a2 ==>
          (DD:(real->real->complex)->real->real->complex) g b1 b2 =
          DD h b1 b2)`
      (fun th -> FIRST_ASSUM(fun gh -> MP_TAC(SPECL [`a1:real`; `a2:real`]
         (MATCH_MP th (MATCH_MP th gh)))) THEN ASM_REWRITE_TAC[ETA_AX]) THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
    BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ
    THENL
     [EXISTS_TAC `abs(b1:real)`; EXISTS_TAC `abs(b2:real)`] THEN
    (CONJ_TAC THENL
      [UNDISCH_TAC `&0 < (b1:real) * a1` THEN UNDISCH_TAC `&0 < (b2:real) * a2`
          THEN
       REWRITE_TAC[REAL_MUL_POS_LT] THEN REAL_ARITH_TAC;
       ALL_TAC]) THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < (b1:real) * a1` THEN UNDISCH_TAC `&0 < (b2:real) * a2`
        THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[REAL_MUL_POS_LT] THEN REAL_ARITH_TAC) in
  let SPLIT_TRANSFORM_LOCAL_CASIMIR_REAL_SHIFT = prove
   (`!h:real^2^2->complex.
       smooth_compact_gl2r h /\ so2_conj_invariant h
       ==> !(lam:complex) (a1:real) (a2:real). ~(a1 * a2 = &0)
           ==> split_transform (\g. local_casimir_real h g - lam * h g) a1 a2 =
               Cx(&1 / &4) * split_transform h a1 a2 -
               Cx(&1 / &4) * torus_euler_sq (split_transform h) a1 a2 -
               lam * split_transform h a1 a2`,
    GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `h:real^2^2->complex` SPLIT_TRANSFORM_LOCAL_CASIMIR_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`])
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `smooth_compact_gl2r (local_casimir_real (h:real^2^2->complex))
        /\
                  so2_conj_invariant (local_casimir_real (h:real^2^2->complex))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`h:real^2^2->complex`; `Cx(&0)`]
          MATCH_CASR_SMOOTH_COMPACT) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX];
        MATCH_MP_TAC SO2_CONJ_INVARIANT_LOCAL_CASIMIR_REAL THEN
        EXISTS_TAC `\z:real^4. (h:real^2^2->complex)
                       (ring_mat2 (z$1) (z$2) (z$3) (z$4))` THEN
        BETA_TAC THEN ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `so2_conj_invariant
                    (\g:real^2^2. local_casimir_real h g - lam * h g)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `so2_conj_invariant (local_casimir_real
                     (h:real^2^2->complex))` THEN
      UNDISCH_TAC `so2_conj_invariant (h:real^2^2->complex)` THEN
      REWRITE_TAC[so2_conj_invariant] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT] THEN
    SUBGOAL_THEN
     `(\u:real^1. local_casimir_real h (ring_mat2 a1 (drop u) (&0) a2))
      integrable_on (:real^1) /\
      (\u:real^1. (h:real^2^2->complex) (ring_mat2 a1 (drop u) (&0) a2))
      integrable_on (:real^1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[VECTOR_4] (BETA_RULE (ISPECL
         [`\z:real^4. local_casimir_real (h:real^2^2->complex)
                        (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
          `a1:real`; `a2:real`] SLICE_INTEGRABLE_SMOOTH_COMPACT_4))) THEN
        MP_TAC(ISPEC `local_casimir_real (h:real^2^2->complex)`
          SMOOTH_COMPACT_GL2R_UNIV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
        MATCH_MP_TAC(REWRITE_RULE[VECTOR_4] (BETA_RULE (ISPECL
         [`\z:real^4. (h:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
             (z$4))`;
          `a1:real`; `a2:real`] SLICE_INTEGRABLE_SMOOTH_COMPACT_4)))] THEN
      ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRAL_COMPLEX_LMUL; INTEGRABLE_COMPLEX_LMUL])
        in
  let MATCH_PS_INT = prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex) (s:complex).
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8)
       ==> (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
           integrable_on interval[lift(&0),lift(&2 * pi)]`,
    REPEAT STRIP_TAC THEN
    MP_TAC ROT8_EXISTS THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!w:complex. (f:complex^2^2->complex)
         (ring_mat2 (w * p) (w * q) (w * r) (w * s)) =
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       ((rr:complex->real^8->real^8) w
          (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL
     [`\ps:real^1. (rr:complex->real^8->real^8)
                     (inv(cexp(Cx(drop ps) * ii)) pow 2)
                     (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s])`;
      `\x:real^8. (f:complex^2^2->complex)
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
        `\w:complex. (rr:complex->real^8->real^8) w
                       (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im
                           s])`;
        `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
      ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]]) in
  let MATCH_V_INT0 = prove
   (`!(psi:complex^2^2->complex) (a1:real) (a2:real).
       smooth_compact_gl2c psi
       ==> (\v:complex. psi(ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2))))
           integrable_on (:complex)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\x:real^8. (psi:complex^2^2->complex)
         (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                    (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `vector[sqrt a1;&0;&0;&0;&0;&0;sqrt a2;&0]:real^8`;
      `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`]
     SMOOTH_COMPACT_SLICE_INTEGRABLE)) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0; SLICE_J8_PROPS] THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_8_LOCAL; REAL_ADD_LID;
                REAL_ADD_RID] THEN
    REWRITE_TAC[GSYM CX_DEF; GSYM RE_DEF; GSYM IM_DEF; COMPLEX]) in
  let MATCH_CENTRAL_SLICE = prove
   (`!(f:complex^2^2->complex) (a1:real) (a2:real).
       su2_bi_invariant f /\
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8) /\
       &0 < a1 /\ &0 < a2
       ==> twisted_split_transform f a1 a2 =
           integral (:complex)
             (\v:complex. Cx(&1 / (&2 * pi)) *
                integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. f(ring_mat2
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt a1))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * v)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt
                                a2)))))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_split_transform] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
    MATCH_MP_TAC SU2_AVERAGE_TWISTED_BI_INVARIANT THEN
    ASM_SIMP_TAC[MATCH_PS_INT]) in
  let TWISTED_SPLIT_TRANSFORM_LOCAL_CASIMIR_HOL_SHIFT = prove
   (`!phi:complex^2^2->complex.
       smooth_compact_gl2c phi /\ su2_bi_invariant phi
       ==> !(lam:complex) (a1:real) (a2:real).
             &0 < a1 /\ &0 < a2
             ==> twisted_split_transform
                   (\g. local_casimir_hol phi g - lam * phi g) a1 a2 =
                 Cx(&1 / &4) * twisted_split_transform phi a1 a2 -
                 Cx(&1 / &4) *
                 torus_euler_sq (twisted_split_transform phi) a1 a2 -
                 lam * twisted_split_transform phi a1 a2`,
    X_GEN_TAC `w:complex^2^2->complex` THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
        STRIP_TAC THEN
    MP_TAC(SPEC `w:complex^2^2->complex` RT2_K5_IV_TWISTED_CASIMIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`])
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `smooth_compact_gl2c (local_casimir_hol (w:complex^2^2->complex)) /\
      su2_bi_invariant (local_casimir_hol (w:complex^2^2->complex))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`w:complex^2^2->complex`; `Cx(&0)`]
        MATCH_CASHOL_REGULAR) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX];
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:complex^2^2->complex`; `lam:complex`]
      MATCH_CASHOL_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!f:complex^2^2->complex. smooth_compact_gl2c f
        ==> (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                    (complex(x$5,x$6)) (complex(x$7,x$8))))
            continuous_on (:real^8)`
    (LABEL_TAC "cont") THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on] o
        CONJUNCT1) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "cont" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME
        `smooth_compact_gl2c (w:complex^2^2->complex)`)) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME
        `smooth_compact_gl2c (local_casimir_hol (w:complex^2^2->complex))`))
      THEN
      ASSUME_TAC(BETA_RULE(MATCH_MP th (ASSUME
        `smooth_compact_gl2c (\g:complex^2^2.
           local_casimir_hol (w:complex^2^2->complex) g - lam * w g)`)))) THEN
    ASM_SIMP_TAC[MATCH_CENTRAL_SLICE] THEN
    SUBGOAL_THEN
     `!(p:complex) (q:complex) (r:complex) (s:complex).
        (\ps. local_casimir_hol (w:complex^2^2->complex)
                (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
        integrable_on interval[lift(&0),lift(&2 * pi)] /\
        (\ps. (w:complex^2^2->complex)
                (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
        integrable_on interval[lift(&0),lift(&2 * pi)]`
    (fun th -> SIMP_TAC[th; INTEGRAL_SUB; INTEGRABLE_COMPLEX_LMUL;
                        INTEGRAL_COMPLEX_LMUL]) THENL
     [REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC MATCH_PS_INT THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING
     `(c:complex) * (a - l * b) = c * a - l * (c * b)`] THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`] (MATCH_MP MATCH_V_INT0
      (MATCH_MP SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE (ASSUME
        `smooth_compact_gl2c (w:complex^2^2->complex)`)))) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`] (MATCH_MP MATCH_V_INT0
      (MATCH_MP SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE (ASSUME
        `smooth_compact_gl2c (local_casimir_hol
           (w:complex^2^2->complex))`)))) THEN
    BETA_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    SIMP_TAC[INTEGRAL_SUB; INTEGRABLE_COMPLEX_LMUL; INTEGRAL_COMPLEX_LMUL]) in
  prove
   (`!(phi:complex^2^2->complex) (F0:real^2^2->complex) (F1:real^2^2->complex)
      (lam:complex).
       smooth_compact_gl2c phi /\ su2_bi_invariant phi /\
       smooth_compact_gl2r F0 /\ smooth_compact_gl2r F1 /\
       so2_bi_weight 0 F0 /\ so2_bi_weight 1 F1 /\
       (!a1 a2. ~(a1 * a2 = &0)
                ==> split_transform (\g. F0 g + F1 g) a1 a2 =
                    twisted_split_transform phi a1 a2)
       ==> !a1 a2. ~(a1 * a2 = &0)
                   ==> split_transform
                         (\g. local_casimir_real (\x. F0 x + F1 x) g -
                              lam * (F0 g + F1 g)) a1 a2 =
                       twisted_split_transform
                         (\g. local_casimir_hol phi g - lam * phi g) a1 a2`,
    MAP_EVERY X_GEN_TAC [`w:complex^2^2->complex`; `F0:real^2^2->complex`;
                         `F1:real^2^2->complex`; `lam:complex`] THEN STRIP_TAC
                             THEN
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `smooth_compact_gl2r (\x:real^2^2. F0 x + F1 x) /\
      so2_conj_invariant (\x:real^2^2. F0 x + F1 x)`
    (MP_TAC o SPECL [`lam:complex`; `a1:real`; `a2:real`] o BETA_RULE o
     MATCH_MP SPLIT_TRANSFORM_LOCAL_CASIMIR_REAL_SHIFT) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_COMPACT_GL2R_ADD THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `so2_conj_invariant (F0:real^2^2->complex) /\
                      so2_conj_invariant (F1:real^2^2->complex)` MP_TAC THENL
         [ASM_MESON_TAC[SO2_BI_WEIGHT_CONJ_INVARIANT];
          REWRITE_TAC[so2_conj_invariant] THEN SIMP_TAC[]]];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `torus_euler_sq (split_transform (\x:real^2^2. F0 x + F1 x)) a1 a2 =
      torus_euler_sq (twisted_split_transform (w:complex^2^2->complex)) a1 a2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TORUS_EULER_SQ_LOCAL_QUADRANT THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[REAL_MUL_LZERO; REAL_LT_REFL]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `&0 < (a1:real) /\ &0 < (a2:real)` THENL
     [MP_TAC(SPECL [`lam:complex`; `a1:real`; `a2:real`]
        (MATCH_MP TWISTED_SPLIT_TRANSFORM_LOCAL_CASIMIR_HOL_SHIFT
          (CONJ (ASSUME `smooth_compact_gl2c (w:complex^2^2->complex)`)
                (ASSUME `su2_bi_invariant (w:complex^2^2->complex)`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:complex^2^2->complex. twisted_split_transform h a1 a2 = Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[twisted_split_transform]; ALL_TAC] THEN
    SUBGOAL_THEN
     `torus_euler_sq (twisted_split_transform (w:complex^2^2->complex)) a1 a2 =
      torus_euler_sq (\(b1:real) (b2:real). Cx(&0)) a1 a2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TORUS_EULER_SQ_LOCAL_QUADRANT THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`] THEN STRIP_TAC THEN
      REWRITE_TAC[twisted_split_transform] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_LT_MUL_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF;
                VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0; COMPLEX_MUL_RZERO;
                COMPLEX_SUB_REFL] THEN
    CONV_TAC COMPLEX_RING);;
