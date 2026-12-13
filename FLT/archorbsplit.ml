(* ========================================================================= *)
(* Orbital integrals of GL_2(R) at split regular elements: Haar measure of   *)
(* GL_2(R) in the split product chart, the diagonal torus Haar measure in    *)
(* coordinates, section integrals, Tonelli/Fubini on real^4, the strip and   *)
(* shear normalization of the split transform and the Iwasawa boxes, ending  *)
(* with GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF: an orbital integral at         *)
(* diag(a1,a2), a1 <> a2, equals mu(box) / nu(torus box) times the split     *)
(* transform over 2 |a1 - a2|. General tools: Lebesgue restriction, change   *)
(* of variables and spike rules for measure integrals, Borel products,       *)
(* real^4 and real^2 product integrals.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 89 of the 92 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/determinants.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/matrix_groups.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "Library/vectorspaces.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/realmatrices.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/archcentrhaar.ml";;
needs "FLT/archorbreal.ml";;
needs "FLT/haargl2.ml";;
needs "FLT/twistedorbital.ml";;
needs "FLT/archgl2.ml";;
type_invention_error := true;;

let archorbsplit_saved_interface = !the_interface;;

prioritize_real();;

let INTEGRAL_0_2PI_PERIODIC_PI = prove
 (`!g:real^1->real^N.
     (!t. g(lift pi + t) = g t) /\
     g integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> integral (interval[lift(&0),lift(&2 * pi)]) g =
         &2 % integral (interval[lift(&0),lift pi]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= pi /\ pi <= &2 * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^1->real^N) integrable_on interval[lift(&0),lift pi]`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INTEGRABLE_SUBINTERVAL)) THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (interval[lift pi,lift(&2 * pi)]) (g:real^1->real^N) =
    integral (interval[lift(&0),lift pi]) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    SUBGOAL_THEN `interval[lift pi,lift(&2 * pi)] =
                  IMAGE (\x. lift pi + x) (interval[lift(&0),lift pi])`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INTERVAL_TRANSLATION; GSYM LIFT_ADD; REAL_ADD_RID;
                  REAL_ARITH `pi + pi = &2 * pi`];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_TRANSLATION] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `lift(&0)`; `lift(&2 * pi)`; `lift pi`]
    INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  VECTOR_ARITH_TAC);;

let SO2_CONJ_ADD_PI = prove
 (`!(t:real) (X:real^2^2).
     ring_mat2 (cos(t + pi)) (sin(t + pi)) (--(sin(t + pi))) (cos(t + pi)) **
     X ** ring_mat2 (cos(t + pi)) (--(sin(t + pi))) (sin(t + pi)) (cos(t + pi))
         =
     ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
     X ** ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)`,
  REWRITE_TAC[SIN_PERIODIC_PI; COS_PERIODIC_PI; REAL_NEG_NEG] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
           SUM_2; ARITH] THEN
  REAL_ARITH_TAC);;

let SPLIT_TRANSFORM_HALF_TURN_SHEAR = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real).
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     (!th:real^1. (\u:real^1. (f:real^2^2->complex)(ring_mat2 (cos(drop th))
         (sin(drop th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th)))) integrable_on (:real^1)) /\
     (\th:real^1. integral (:real^1) (\u:real^1.
         (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop th))
         (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> integral (interval[lift(&0),lift pi])
           (\th:real^1. integral (:real^1) (\x:real^1.
               (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop th))
               (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 ((a1 - a2) * drop x) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))) =
         Cx(pi / abs(a1 - a2)) * split_transform f a1 a2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!th:real^1. integral (:real^1) (\x:real^1. (f:real^2^2->complex)(ring_mat2
       (cos(drop th)) (sin(drop th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 ((a1 - a2) * drop x) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th)))) =
                inv(abs(a1 - a2)) % integral (:real^1) (\u:real^1.
                    (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop
                    th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `th:real^1` THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`\u:real^1. (f:real^2^2->complex)(ring_mat2 (cos(drop th))
        (sin(drop th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th)))`;
                   `integral (:real^1) (\u:real^1.
                       (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop
                       th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))`;
                   `(:real^1)`; `a1 - a2:real`; `vec 0:real^1`]
      HAS_INTEGRAL_AFFINITY) THEN
    ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL; REAL_SUB_0] THEN
    REWRITE_TAC[DIMINDEX_1; REAL_POW_1; VECTOR_ADD_RID; VECTOR_MUL_RZERO;
                VECTOR_NEG_0; DROP_CMUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^1` THEN
    EXISTS_TAC `(a1 - a2) % (y:real^1)` THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_SUB_0; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\th:real^1. integral (:real^1) (\u:real^1.
      (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop th))
      (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))) integrable_on interval[lift(&0),lift pi]` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INTEGRABLE_SUBINTERVAL)) THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; LIFT_DROP] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `(\th:real^1. integral (:real^1) (\u:real^1.
      (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop th))
      (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th)))))` INTEGRAL_0_2PI_PERIODIC_PI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `pi + x = x + pi`] THEN
    REWRITE_TAC[SO2_CONJ_ADD_PI];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `integral (interval[lift(&0),lift pi])
                  (\th:real^1. inv(abs(a1 - a2)) %
                     integral (:real^1) (\u:real^1.
                         (f:real^2^2->complex)(ring_mat2 (cos(drop th))
                         (sin(drop th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th))))) =
                inv(abs(a1 - a2)) % integral (interval[lift(&0),lift pi])
                    (\th:real^1. integral (:real^1) (\u:real^1.
                    (f:real^2^2->complex)(ring_mat2 (cos(drop th)) (sin(drop
                    th)) (--(sin(drop th))) (cos(drop th)) **
         ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
             th)))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[split_transform] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(abs(a1 - a2) = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_ZERO; REAL_SUB_0]; ALL_TAC] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let SECTION_CONJ_DIAG_REAL2 = prove
 (`!(a1:real) (a2:real) (t:real) (u:real).
     matrix_inv(ring_mat2 (&1) u (&0) (&1) **
                ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) **
     ring_mat2 a1 (&0) (&0) a2 **
     (ring_mat2 (&1) u (&0) (&1) **
      ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) =
     ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
     ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
     ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 (&1) u (&0) (&1) **
               ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) =
    ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
    ring_mat2 (&1) (--u) (&0) (&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let KS_CONJ_DIAG_REAL2 = prove
 (`!(a1:real) (a2:real) (b1:real) (b2:real) (t:real) (u:real).
     ~(b1 * b2 = &0)
     ==> matrix_inv(ring_mat2 b1 (b1 * u) (&0) b2 **
                    ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) **
         ring_mat2 a1 (&0) (&0) a2 **
         (ring_mat2 b1 (b1 * u) (&0) b2 **
          ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) =
         ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
         ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
         ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC
      THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 b1 (b1 * u) (&0) b2 **
               ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) =
    ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
    ring_mat2 (inv b1) (--(u * inv b2)) (&0) (inv b2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    UNDISCH_TAC `~(b1 = &0)` THEN UNDISCH_TAC `~(b2 = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(b1 = &0)` THEN UNDISCH_TAC `~(b2 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let ELLIPTIC_CHART_CONJ_REAL2 = prove
 (`!(r:real) (t:real) (x:real) (y:real) (g:real^2^2).
     ~(r = &0) /\ ~(y = &0) /\
     g ** ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) =
     ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) ** g
     ==> matrix_inv(ring_mat2 (r * cos t) (r * sin t) (--(r * sin t))
                              (r * cos t) **
                    matrix_inv(ring_mat2 y x (&0) (&1))) ** g **
         (ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) **
          matrix_inv(ring_mat2 y x (&0) (&1))) =
         ring_mat2 y x (&0) (&1) ** g ** matrix_inv(ring_mat2 y x (&0) (&1))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `e = ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos
      t)` THEN
  ABBREV_TAC `U = ring_mat2 y x (&0) (&1)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `invertible(e:real^2^2) /\ invertible(U:real^2^2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; ring_mat2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN UNDISCH_TAC `~(r = &0)` THEN
    UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATRIX_INV_MUL; INVERTIBLE_MATRIX_INV; MATRIX_INV_INV] THEN
  MP_TAC(MATCH_MP MATRIX_INV (ASSUME `invertible(e:real^2^2)`)) THEN STRIP_TAC
      THEN
  REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[MATRIX_MUL_ASSOC; MATRIX_MUL_LID]);;

let EPS_CONJ_ELLIPTIC_REAL2 = prove
 (`!(r:real) (t:real).
     ring_mat2 (&1) (&0) (&0) (-- &1) **
     ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) **
     ring_mat2 (&1) (&0) (&0) (-- &1) =
     ring_mat2 (r * cos(--t)) (r * sin(--t)) (--(r * sin(--t))) (r * cos(--t))`,
  REWRITE_TAC[SIN_NEG; COS_NEG] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  REAL_ARITH_TAC);;

let ELLIPTIC_ELT_COMM_REAL2 = prove
 (`!(s:real) (p:real) (r:real) (t:real).
     ring_mat2 (s * cos p) (s * sin p) (--(s * sin p)) (s * cos p) **
     ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) =
     ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t) **
     ring_mat2 (s * cos p) (s * sin p) (--(s * sin p)) (s * cos p)`,
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  REAL_ARITH_TAC);;

let KS_CHART_MATRIX_REAL4 = prove
 (`!p:real^4.
     vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2 =
     ring_mat2 (p$1) (p$1 * p$4) (&0) (p$2) **
     ring_mat2 (cos(p$3)) (--(sin(p$3))) (sin(p$3)) (cos(p$3))`,
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let ELLIPTIC_CHART_MATRIX_REAL4 = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> vector[vector[p$1 * cos(p$2) / p$3;
                       p$1 * sin(p$2) - p$1 * cos(p$2) * p$4 / p$3];
                vector[--(p$1 * sin(p$2)) / p$3;
                       p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3]]:real^2^2 =
         ring_mat2 (p$1 * cos(p$2)) (p$1 * sin(p$2)) (--(p$1 * sin(p$2)))
                   (p$1 * cos(p$2)) **
         matrix_inv(ring_mat2 (p$3) (p$4) (&0) (&1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `matrix_inv(ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1)) =
                ring_mat2 (inv(p$3)) (--(p$4 * inv(p$3))) (&0) (&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH; VECTOR_2] THEN
  UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD);;

let MATRIX_CONJ_RIGHT_INV_COMMUTING = prove
 (`!(e:real^N^N) (g:real^N^N) (v:real^N^N).
     invertible e /\ invertible v /\ g ** e = e ** g
     ==> matrix_inv(e ** matrix_inv v) ** g ** (e ** matrix_inv v) =
         v ** g ** matrix_inv v`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MATRIX_INV_MUL; INVERTIBLE_MATRIX_INV; MATRIX_INV_INV] THEN
  MP_TAC(MATCH_MP MATRIX_INV (ASSUME `invertible(e:real^N^N)`)) THEN
  STRIP_TAC THEN
  REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[MATRIX_MUL_ASSOC; MATRIX_MUL_LID]);;

let ELLIPTIC_NEG_CHART_MATRIX_REAL4 = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> vector[vector[p$1 * cos(p$2) / p$3;
                       --(p$1 * cos(p$2) * p$4 / p$3) - p$1 * sin(p$2)];
                vector[--(p$1 * sin(p$2)) / p$3;
                       p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2 =
         ring_mat2 (p$1 * cos(p$2)) (p$1 * sin(p$2)) (--(p$1 * sin(p$2)))
                   (p$1 * cos(p$2)) **
         matrix_inv(ring_mat2 (p$3) (p$4) (&0) (&1) **
                    ring_mat2 (&1) (&0) (&0) (-- &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `matrix_inv(ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1) **
                           ring_mat2 (&1) (&0) (&0) (-- &1)) =
                ring_mat2 (inv(p$3)) (--(p$4 * inv(p$3))) (&0) (-- &1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH; VECTOR_2] THEN
  UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD);;

let HAS_REAL_INTEGRAL_INV_1_EXP_1 = prove
 (`(inv has_real_integral &1) (real_interval[&1,exp(&1)])`,
  SUBGOAL_THEN `&1 <= exp(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`log`; `inv:real->real`; `&1`; `exp(&1)`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[LOG_EXP; LOG_1; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REAL_ARITH_TAC);;

let MEASURE_REAL_INTEGRAL_DENSITY_POS =
  let ZT_MMUL = prove
   (`!(m:A measure_space) (u:A->real) (g:A->real).
          measure_measurable m (lift o u) /\ measure_measurable m (lift o g)
          ==> measure_measurable m (lift o (\x. u x * g x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `lift o (\x:A. (u:A->real) x * (g:A->real) x) =
      (\p:real^(1,1)finite_sum. drop(fstcart p) % sndcart p) o
      (\x. pastecart ((lift o u) x) ((lift o g) x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP; LIFT_CMUL];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MUL THEN
      REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]]) in
  let ZT_MINV = prove
   (`!(m:A measure_space) (g:A->real).
          measure_measurable m (lift o g) /\
          (!x. x IN measure_carrier m ==> &0 < g x)
          ==> measure_measurable m (lift o (\x. inv(g x)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    X_GEN_TAC `t:real^1->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `{y:real^1 | y IN {z:real^1 | &0 < drop z} /\ lift(inv(drop y)) IN
        t}` o
      REWRITE_RULE[measure_measurable]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(\y:real^1. lift(inv(drop y))) = lift o inv o drop`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID; IN_ELIM_THM] THEN
        MESON_TAC[REAL_LT_IMP_NZ];
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; LIFT_DROP] THEN
      ASM_MESON_TAC[]]) in
  let ZT_MEQ = prove
   (`!(m:A measure_space) (g:A->real) (u:A->real).
          measure_measurable m (lift o g) /\
          (!x. x IN measure_carrier m ==> &0 < g x)
          ==> (measure_measurable m (lift o (\x. u x * g x)) <=>
               measure_measurable m (lift o u))`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC `lift o (\x:A. ((u:A->real) x * (g:A->real) x) * inv(g x))`
        THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ZT_MMUL THEN ASM_SIMP_TAC[ZT_MINV];
        REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID]];
      MATCH_MP_TAC ZT_MMUL THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(m:A measure_space) (g:A->real) (u:A->real).
          measure_measurable m (lift o g) /\
          (!x. x IN measure_carrier m ==> &0 < g x)
          ==> (measure_real_integrable (density_measure m g) u <=>
               measure_real_integrable m (\x. u x * g x)) /\
              measure_real_integral (density_measure m g) u =
              measure_real_integral m (\x. u x * g x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`] DENSITY_MEASURE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v:A->real. measure_measurable (density_measure m (g:A->real)) (lift o
       v) <=>
                  measure_measurable m (lift o v)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[measure_measurable]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real.
        measure_measurable m (lift o v) /\
        (!x. x IN measure_carrier m ==> &0 <= v x)
        ==> (measure_real_integrable (density_measure m (g:A->real)) v <=>
             measure_real_integrable m (\x. v x * g x)) /\
            measure_real_integral (density_measure m g) v =
            measure_real_integral m (\x. v x * g x)`
    (LABEL_TAC "dens") THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_DENSITY
       THEN
      ASM_SMT_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_measurable m (lift o (u:A->real))` THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `~measure_real_integrable (density_measure m (g:A->real)) (u:A->real) /\
        ~measure_real_integrable m (\x. u x * g x)`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; ZT_MEQ];
        ASM_REWRITE_TAC[measure_real_integral]]] THEN
    SUBGOAL_THEN
     `measure_real_integrable (density_measure m (g:A->real)) (u:A->real) <=>
      measure_real_integrable m (\x. u x * g x)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
      ASM_SIMP_TAC[ZT_MEQ] THEN
      USE_THEN "dens" (MP_TAC o SPEC `\x. abs((u:A->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x. abs((u:A->real) x) * (g:A->real) x`;
                     `\x. abs((u:A->real) x * (g:A->real) x)`]
             MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < (g:A->real) x` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < (x:real) ==> abs x = x`];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `measure_real_integrable m (\x. (u:A->real) x * (g:A->real)
      x)`
    THENL [ALL_TAC; ASM_REWRITE_TAC[measure_real_integral]] THEN
    SUBGOAL_THEN `measure_real_integrable (density_measure m (g:A->real))
      (u:A->real)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dens" (MP_TAC o SPEC `\x. max ((u:A->real) x) (&0)`) THEN
    USE_THEN "dens" (MP_TAC o SPEC `\x. max (--((u:A->real) x)) (&0)`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. (u:A->real) x * (g:A->real) x`;
                   `\x. max ((u:A->real) x) (&0) * (g:A->real) x`;
                   `\x. max (--((u:A->real) x)) (&0) * (g:A->real) x`]
           MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[ZT_MEQ]; ASM_MESON_TAC[]; ASM_SMT_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; GSYM REAL_SUB_RDISTRIB;
                     REAL_ARITH `&0 <= max (a:real) (&0)`;
                     REAL_ARITH `max (a:real) (&0) - max (--a) (&0) = a`]];
      SIMP_TAC[]]);;

let MEASURE_INTEGRAL_DENSITY_POS = prove
 (`!(m:A measure_space) (g:A->real) (h:A->real^N).
        measure_measurable m (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 < g x)
        ==> (measure_integrable (density_measure m g) h <=>
             measure_integrable m (\x. g x % h x)) /\
            measure_integral (density_measure m g) h =
            measure_integral m (\x. g x % h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable (density_measure m g)
               (\x. (h:A->real^N) x$i) <=>
             measure_real_integrable m (\x. ((g:A->real) x % h x)$i)) /\
            measure_real_integral (density_measure m g) (\x. h x$i) =
            measure_real_integral m (\x. (g x % h x)$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. ((g:A->real) x % (h:A->real^N) x)$i) = (\x. h x$i * g x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_DENSITY_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (density_measure m g) (h:A->real^N) <=>
    measure_integrable m (\x. (g:A->real) x % h x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

let SCALED_MEASURE_REAL_INTEGRAL_NONNEG =
  let RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  prove
 (`!(m:A measure_space) (m':A measure_space) (a:real) (g:A->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
     (!x. x IN measure_carrier m ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\ t < (g:A->real) x} IN measure_sets m /\
        {x | x IN measure_carrier m /\ t < g x} IN measure_sets m'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable m' (lift o (g:A->real))` THEN
    UNDISCH_TAC `measure_measurable m (lift o (g:A->real))` THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. (measure_value m' {x | x IN measure_carrier m /\ t < (g:A->real) x} =
         a * measure_value m {x | x IN measure_carrier m /\ t < g x}) /\
        ({x | x IN measure_carrier m /\ t < g x} IN measure_finite m' <=>
         {x | x IN measure_carrier m /\ t < g x} IN measure_finite m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "rel" (MP_TAC o SPEC
     `{x | x IN measure_carrier m /\ t < (g:A->real) x}`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:A->real) x`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RIC];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[measure_real_integral] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let BOREL_SCALED_MEASURE_REAL_INTEGRAL =
  let lemma_bor_sup = prove
   (`!(top:A topology) (g:A->real) (t:real).
       borel_measurable_map (top,euclidean) (lift o g)
       ==> borel_in top {x | x IN topspace top /\ t < g x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(MP_TAC o SPEC `{y:real^1 | t < drop y}` o CONJUNCT2) THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]) in
      let RIC = prove
       (`!(g:real->real) (s:real->bool) (c:real).
           ~(c = &0)
           ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
        REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
            MATCH_MP REAL_INTEGRABLE_LMUL) THEN
          ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
          ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
      prove
     (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
        (g:A->real).
         &0 < a /\ measure_carrier m = topspace top /\
         measure_carrier m' = topspace top /\
         (!s. borel_in top s
              ==> s IN measure_sets m /\ s IN measure_sets m' /\
                  (s IN measure_finite m' <=> s IN measure_finite m) /\
                  measure_value m' s = a * measure_value m s) /\
         borel_measurable_map (top,euclidean) (lift o g) /\
         (!x. x IN topspace top ==> &0 <= g x)
         ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
             measure_real_integral m' g = a * measure_real_integral m g`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
        STRIP_ASSUME_TAC)))) THEN
      SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `!t. {x | x IN topspace top /\ t < (g:A->real) x} IN measure_sets m /\
            {x | x IN topspace top /\ t < g x} IN measure_sets m' /\
            ({x | x IN topspace top /\ t < g x} IN measure_finite m' <=>
             {x | x IN topspace top /\ t < g x} IN measure_finite m) /\
            measure_value m' {x | x IN topspace top /\ t < g x} =
            a * measure_value m {x | x IN topspace top /\ t < g x}`
      ASSUME_TAC THENL
       [GEN_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[lemma_bor_sup];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_measurable m (lift o (g:A->real)) /\
        measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x) /\
        (!x. x IN measure_carrier m' ==> &0 <= g x)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RIC];
        ASM_REWRITE_TAC[]] THEN
      ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
       [ALL_TAC;
        ONCE_REWRITE_TAC[measure_real_integral] THEN
        ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
      SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
        MEASURE_REAL_INTEGRABLE_POS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRABLE_POSNEG_EQ = prove
     (`!(mu:A measure_space) (f:A->real).
         measure_real_integrable mu f <=>
         measure_real_integrable mu (\x. max (f x) (&0)) /\
         measure_real_integrable mu (\x. max (--(f x)) (&0))`,
      REPEAT GEN_TAC THEN EQ_TAC THENL
       [SIMP_TAC[MEASURE_REAL_INTEGRAL_POSNEG];
        STRIP_TAC THEN
        MP_TAC(ISPECL [`mu:A measure_space`; `\x. max ((f:A->real) x) (&0)`;
                       `\x. max (--((f:A->real) x)) (&0)`]
                         MEASURE_REAL_INTEGRAL_SUB) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a /\ c ==> b`)
          THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC]);;

let BOREL_SCALED_MEASURE_REAL_INTEGRAL_SIGNED =
  let cmax = prove
   (`!c. continuous_map (euclidean,euclidean)
           (\y:real^1. lift(max (c * drop y) (&0)))`,
    GEN_TAC THEN
    MP_TAC(ISPECL [`\x:real^1. c % x`; `\x:real^1. vec 0:real^1`;
                   `(:real^1)`] CONTINUOUS_ON_MAX) THEN
    SIMP_TAC[CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN; SUBTOPOLOGY_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    SIMP_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_1; FORALL_1; LAMBDA_BETA; LE_REFL;
             drop; LIFT_COMPONENT; VEC_COMPONENT; VECTOR_MUL_COMPONENT]) in
  prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) (lift o g)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. borel_measurable_map (top,euclidean)
          (lift o (\x. max (c * (g:A->real) x) (&0)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `lift o (\x. max (c * (g:A->real) x) (&0)) =
      (\y:real^1. lift(max (c * drop y) (&0))) o lift o g`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; cmax];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x. max (&1 * (g:A->real) x) (&0)`]
         BOREL_SCALED_MEASURE_REAL_INTEGRAL) THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x. max (-- &1 * (g:A->real) x) (&0)`]
         BOREL_SCALED_MEASURE_REAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_POSNEG_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [MP_TAC(MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG
      (ASSUME `measure_real_integrable m (g:A->real)`)) THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[REAL_MUL_RZERO]]);;

let MEASURE_INTEGRAL_BOREL_SCALED_MEASURE = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (f:A->real^N).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable m' (\x. (f:A->real^N) x$i) <=>
             measure_real_integrable m (\x. f x$i)) /\
            measure_real_integral m' (\x. f x$i) =
            a * measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
       BOREL_SCALED_MEASURE_REAL_INTEGRAL_SIGNED THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lift o (\x. (f:A->real^N) x$i) = (\y:real^N. lift(y$i)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MP_TAC(ISPECL [`\y:real^N. lift(y$i)`; `(:real^N)`]
      CONTINUOUS_MAP_EUCLIDEAN) THEN
    ASM_SIMP_TAC[SUBTOPOLOGY_UNIV; CONTINUOUS_ON_LIFT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m' (f:A->real^N) <=> measure_integrable m f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_RZERO] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]);;

let GL2_REAL_HAAR_INTEGRAL_EQ_LEBESGUE_DENSITY = prove
 (`!mu. haar_measure (general_linear_group real_ring)
          (general_linear_topology real_ring euclideanreal) mu
        ==> ?c. &0 < c /\
            !fq:real^2^2->real^N.
              borel_measurable_map
               (general_linear_topology real_ring euclideanreal,euclidean) fq
              ==> (measure_integrable mu fq <=>
                   measure_integrable
                    (restrict_measure lebesgue_measure
                      {x:real^4 | ~(det(vector[vector[x$1; x$2];
                                               vector[x$3; x$4]]:real^2^2) =
                                    &0)})
                    (\x. inv(det(vector[vector[x$1; x$2];
                                        vector[x$3; x$4]]:real^2^2) pow 2) %
                         fq(vector[vector[x$1; x$2]; vector[x$3; x$4]]))) /\
                  measure_integral mu fq =
                  c % measure_integral
                    (restrict_measure lebesgue_measure
                      {x:real^4 | ~(det(vector[vector[x$1; x$2];
                                               vector[x$3; x$4]]:real^2^2) =
                                    &0)})
                    (\x. inv(det(vector[vector[x$1; x$2];
                                        vector[x$3; x$4]]:real^2^2) pow 2) %
                         fq(vector[vector[x$1; x$2]; vector[x$3; x$4]]))`,
  let comp4 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                (ISPEC `euclidean:(real^4)topology` CONTINUOUS_MAP_ID)) in
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
      EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_DET_SQ_INV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `fq:real^2^2->real^N` THEN DISCH_TAC THEN
  ABBREV_TAC `S = {x:real^4 | ~(det(vector[vector[x$1; x$2];
                     vector[x$3; x$4]]:real^2^2) = &0)}` THEN
  ABBREV_TAC `w = \x:real^4. inv(det(vector[vector[x$1; x$2];
                     vector[x$3; x$4]]:real^2^2) pow 2)` THEN
  ABBREV_TAC `gl = \x:real^4. vector[vector[x$1; x$2];
                     vector[x$3; x$4]]:real^2^2` THEN
  SUBGOAL_THEN `!x:real^4. det((gl:real^4->real^2^2) x) =
                           x$1 * x$4 - x$2 * x$3` ASSUME_TAC THENL
   [EXPAND_TAC "gl" THEN REWRITE_TAC[DET_2; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `open(S:real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SUBGOAL_THEN `{x:real^4 | ~(det(vector[vector[x$1; x$2];
                     vector[x$3; x$4]]:real^2^2) = &0)} =
                  {x | x IN topspace euclidean /\
                       (\x:real^4. x$1 * x$4 - x$2 * x$3) x IN
                       (:real) DIFF {&0}}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; DET_2; VECTOR_2; TOPSPACE_EUCLIDEAN;
                  IN_UNIV; IN_DIFF; IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp4];
      REWRITE_TAC[GSYM REAL_OPEN_IN] THEN
      SIMP_TAC[REAL_OPEN_DIFF; REAL_OPEN_UNIV; REAL_CLOSED_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:real^4->bool) IN measure_sets lebesgue_measure`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                 LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (restrict_measure lebesgue_measure S)
      (lift o (w:real^4->real)) /\
    (!x. x IN measure_carrier (restrict_measure lebesgue_measure S)
         ==> &0 < w x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_LEBESGUE_CONTINUOUS_OPEN THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[DET_2; VECTOR_2] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM;
                  REAL_POW_EQ_0] THEN
      SIMP_TAC[ARITH_EQ] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp4];
      EXPAND_TAC "S" THEN EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_INV THEN
      ASM_SIMP_TAC[REAL_POW_LT2_ODD; REAL_LT_SQUARE; REAL_POW_2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`restrict_measure lebesgue_measure (S:real^4->bool)`;
                 `w:real^4->real`; `(fq:real^2^2->real^N) o
                     (gl:real^4->real^2^2)`]
    MEASURE_INTEGRAL_DENSITY_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gl:real^4->real^2^2`;
                 `group_carrier(general_linear_group real_ring:
                    (real^2^2)group)`;
                 `density_measure (restrict_measure lebesgue_measure S)
                    (w:real^4->real)`; `fq:real^2^2->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`restrict_measure lebesgue_measure (S:real^4->bool)`;
                   `w:real^4->real`] DENSITY_MEASURE_POS) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP_REAL_RING;
                INVERTIBLE_DET_NZ] THEN
    EXPAND_TAC "gl" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`general_linear_topology real_ring euclideanreal:
                   (real^2^2)topology`;
                 `pushforward_measure (gl:real^4->real^2^2)
                    (group_carrier(general_linear_group real_ring))
                    (density_measure (restrict_measure lebesgue_measure S)
                      (w:real^4->real))`;
                 `mu:(real^2^2)measure_space`; `c:real`;
                 `fq:real^2^2->real^N`]
    MEASURE_INTEGRAL_BOREL_SCALED_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    UNDISCH_TAC `haar_measure (general_linear_group real_ring)
          (general_linear_topology real_ring euclideanreal)
          (mu:(real^2^2)measure_space)` THEN
    REWRITE_TAC[haar_measure; radon_measure;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`gl:real^4->real^2^2`;
                   `group_carrier(general_linear_group real_ring:
                      (real^2^2)group)`;
                   `density_measure (restrict_measure lebesgue_measure S)
                      (w:real^4->real)`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`restrict_measure lebesgue_measure (S:real^4->bool)`;
                   `w:real^4->real`] DENSITY_MEASURE_POS) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP_REAL_RING;
                INVERTIBLE_DET_NZ] THEN
    EXPAND_TAC "gl" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[o_DEF] THEN EXPAND_TAC "w" THEN EXPAND_TAC "gl" THEN
  REWRITE_TAC[]);;

let RESTRICT_MEASURE_INTEGRAL_EQ = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) g <=>
             measure_integrable m (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m e) g =
            measure_integral m (\x. if x IN e then g x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT; MEASURE_REAL_INTEGRAL_RESTRICT]);;

let MEASURE_INTEGRAL_RESTRICT_LEBESGUE = prove
 (`!(s:real^M->bool) (f:real^M->real^N).
        lebesgue_measurable s
        ==> (measure_integrable (restrict_measure lebesgue_measure s) f <=>
             f absolutely_integrable_on s) /\
            (f absolutely_integrable_on s
             ==> measure_integral (restrict_measure lebesgue_measure s) f =
                 integral s f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:real^M->bool) IN measure_sets lebesgue_measure`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE_INTEGRAL_EQ; MEASURE_INTEGRABLE_LEBESGUE;
               ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_INTEGRAL_LEBESGUE o
    lhand o snd) THEN
  ASM_REWRITE_TAC[MEASURE_INTEGRABLE_LEBESGUE;
                  ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]);;

let MEASURE_INTEGRAL_RESTRICT_LEBESGUE_CHANGE_OF_VARIABLES = prove
 (`!(g:real^M->real^M) (g':real^M->real^M->real^M) (D:real^M->bool)
    (fv:real^M->real^N).
     lebesgue_measurable D /\
     (!x. x IN D ==> (g has_derivative g' x) (at x within D)) /\
     (!x y. x IN D /\ y IN D /\ g x = g y ==> x = y)
     ==> (measure_integrable (restrict_measure lebesgue_measure (IMAGE g D))
            fv <=>
          measure_integrable (restrict_measure lebesgue_measure D)
            (\x. abs(det(matrix(g' x))) % fv(g x))) /\
         measure_integral (restrict_measure lebesgue_measure (IMAGE g D)) fv =
         measure_integral (restrict_measure lebesgue_measure D)
           (\x. abs(det(matrix(g' x))) % fv(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lebesgue_measurable (IMAGE (g:real^M->real^M) D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
    ASM_REWRITE_TAC[LE_REFL; differentiable_on; differentiable] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fv:real^M->real^N`; `g:real^M->real^M`;
                 `g':real^M->real^M->real^M`; `D:real^M->bool`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\x. abs(det(matrix((g':real^M->real^M->real^M) x))) %
          (fv:real^M->real^N)(g x)) absolutely_integrable_on D <=>
     fv absolutely_integrable_on IMAGE g D) /\
    (fv absolutely_integrable_on IMAGE g D
     ==> integral (IMAGE g D) fv =
         integral D (\x. abs(det(matrix(g' x))) % fv(g x)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `integral D (\x. abs(det(matrix((g':real^M->real^M->real^M)
                     x))) % (fv:real^M->real^N)(g x))` th) THEN
      MP_TAC(SPEC `integral (IMAGE (g:real^M->real^M) D)
                     (fv:real^M->real^N)` th)) THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE] THEN
  ASM_CASES_TAC
   `(fv:real^M->real^N) absolutely_integrable_on
    IMAGE (g:real^M->real^M) (D:real^M->bool)`
  THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE];
    REWRITE_TAC[measure_integral] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE]]);;

let MEASURE_INTEGRAL_RESTRICT_LEBESGUE_SPIKE = prove
 (`!(s:real^M->bool) t (fv:real^M->real^N).
     lebesgue_measurable s /\ lebesgue_measurable t /\
     negligible (s DIFF t UNION t DIFF s)
     ==> (measure_integrable (restrict_measure lebesgue_measure s) fv <=>
          measure_integrable (restrict_measure lebesgue_measure t) fv) /\
         measure_integral (restrict_measure lebesgue_measure s) fv =
         measure_integral (restrict_measure lebesgue_measure t) fv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(fv:real^M->real^N) absolutely_integrable_on s <=>
    fv absolutely_integrable_on t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE] THEN
  ASM_CASES_TAC `(fv:real^M->real^N) absolutely_integrable_on t` THENL
   [SUBGOAL_THEN `(fv:real^M->real^N) absolutely_integrable_on s`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE] THEN
    MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[measure_integral] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_LEBESGUE]]);;

let SPLIT_PRODUCT_REAL4_LEBESGUE_INTEGRAL =
  let comp4 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                (ISPEC `euclidean:(real^4)topology` CONTINUOUS_MAP_ID)) in
  let open_nz = prove
   (`!e. continuous_map (euclidean,euclideanreal) e
         ==> open {x:real^4 | ~(e x = &0)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{x:real^4 | ~(e x = &0)} =
                  {x | x IN topspace euclidean /\ e x IN (:real) DIFF {&0}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  IN_DIFF; IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[GSYM REAL_OPEN_IN] THEN
    SIMP_TAC[REAL_OPEN_DIFF; REAL_OPEN_UNIV; REAL_CLOSED_SING]) in
  prove
 (`!fv:real^4->real^N.
     (measure_integrable
        (restrict_measure lebesgue_measure
           {y:real^4 | ~(y$1 * y$4 - y$2 * y$3 = &0)}) fv <=>
      measure_integrable
        (restrict_measure lebesgue_measure
           {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
        (\p. abs(p$1 * p$2) %
             fv(vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                       p$1 * p$4 * cos(p$3) - p$1 * sin(p$3);
                       p$2 * sin(p$3); p$2 * cos(p$3)]))) /\
     measure_integral
        (restrict_measure lebesgue_measure
           {y:real^4 | ~(y$1 * y$4 - y$2 * y$3 = &0)}) fv =
     measure_integral
        (restrict_measure lebesgue_measure
           {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
        (\p. abs(p$1 * p$2) %
             fv(vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                       p$1 * p$4 * cos(p$3) - p$1 * sin(p$3);
                       p$2 * sin(p$3); p$2 * cos(p$3)]))`,
  GEN_TAC THEN
  MP_TAC(ISPECL
    [`(\x:real^4. vector[x$1 * cos(x$3) + x$1 * x$4 * sin(x$3);
                         x$1 * x$4 * cos(x$3) - x$1 * sin(x$3);
                         x$2 * sin(x$3); x$2 * cos(x$3)]:real^4)`;
     `\p:real^4. \h:real^4. (vector[vector[cos(p$3) + p$4 * sin(p$3); &0;
                          p$1 * p$4 * cos(p$3) - p$1 * sin(p$3); p$1 *
                              sin(p$3)];
                   vector[p$4 * cos(p$3) - sin(p$3); &0;
                          --(p$1 * p$4 * sin(p$3)) - p$1 * cos(p$3); p$1 *
                              cos(p$3)];
                   vector[&0; sin(p$3); p$2 * cos(p$3); &0];
                   vector[&0; cos(p$3); --(p$2 * sin(p$3)); &0]]:real^4^4) **
                       h`;
     `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}`;
     `fv:real^4->real^N`]
    MEASURE_INTEGRAL_RESTRICT_LEBESGUE_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      SUBGOAL_THEN
       `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
        {p | ~(p$1 * p$2 = &0)} INTER {p | p$3 > &0} INTER {p | p$3 < pi}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
       [MATCH_MP_TAC open_nz THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
        REWRITE_TAC[comp4];
        MATCH_MP_TAC OPEN_INTER THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT;
                    OPEN_HALFSPACE_COMPONENT_LT]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      REWRITE_TAC[SPLIT_PRODUCT_REAL4_HAS_DERIVATIVE];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[SPLIT_PRODUCT_REAL4_INJECTIVE]];
    ALL_TAC] THEN
  REWRITE_TAC[SPLIT_PRODUCT_REAL4_IMAGE] THEN
  REWRITE_TAC[SPLIT_PRODUCT_REAL4_DET; REAL_ABS_NEG] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_RESTRICT_LEBESGUE_SPIKE THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN MATCH_MP_TAC open_nz THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp4];
    MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    SUBGOAL_THEN
     `{y:real^4 | ~(y$1 * y$4 - y$2 * y$3 = &0) /\ ~(y$3 = &0)} =
      {y | ~((y$1 * y$4 - y$2 * y$3) * y$3 = &0)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; REAL_ENTIRE; DE_MORGAN_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC open_nz THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
    REWRITE_TAC[comp4] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp4];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{y:real^4 | y$3 = &0}` THEN
    REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]]);;

let GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART =
  let ainv = prove
   (`!t u. u = t ==> abs t * inv(u pow 2) = inv(abs t)`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    ASM_CASES_TAC `abs(t:real) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_INV_0];
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]) in
  prove
 (`!mu. haar_measure (general_linear_group real_ring)
          (general_linear_topology real_ring euclideanreal) mu
        ==> ?c. &0 < c /\
            !fq:real^2^2->real^N.
              borel_measurable_map
               (general_linear_topology real_ring euclideanreal,euclidean) fq
              ==> (measure_integrable mu fq <=>
                   measure_integrable
                    (restrict_measure lebesgue_measure
                      {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
                    (\p. inv(abs(p$1 * p$2)) %
                         fq(vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                          p$1 * p$4 * cos(p$3) - p$1 *
                                    sin(p$3)];
                                   vector[p$2 * sin(p$3); p$2 * cos(p$3)]]))) /\
                  measure_integral mu fq =
                  c % measure_integral
                    (restrict_measure lebesgue_measure
                      {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
                    (\p. inv(abs(p$1 * p$2)) %
                         fq(vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                          p$1 * p$4 * cos(p$3) - p$1 *
                                    sin(p$3)];
                                   vector[p$2 * sin(p$3); p$2 * cos(p$3)]]))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GL2_REAL_HAAR_INTEGRAL_EQ_LEBESGUE_DENSITY) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `fq:real^2^2->real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fq:real^2^2->real^N`) THEN
  ASM_REWRITE_TAC[DET_2; VECTOR_2] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SPLIT_PRODUCT_REAL4_LEBESGUE_INTEGRAL] THEN
  BETA_TAC THEN REWRITE_TAC[VECTOR_4; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!p:real^4. abs(p$1 * p$2) *
       inv(((p$1 * cos(p$3) + p$1 * p$4 * sin(p$3)) * p$2 * cos(p$3) -
            (p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)) * p$2 * sin(p$3)) pow 2) =
       inv(abs(p$1 * p$2))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC ainv THEN
  MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let REAL4_TWIZZLE_PASTECART = prove
 (`!(x:real^2) (y:real^2).
     (lambda i. (pastecart x y)$I i):real^4 = vector[x$1; x$2; y$1; y$2]`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; LAMBDA_BETA; VECTOR_4; ARITH;
           I_THM; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DIMINDEX_FINITE_SUM_2_2 = prove
 (`dimindex(:(2,2)finite_sum) = dimindex(:4)`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_2; DIMINDEX_4] THEN ARITH_TAC);;

let REAL4_TWIZZLE_IMAGE_UNIV = prove
 (`IMAGE (\x:real^(2,2)finite_sum. (lambda i. x$I i):real^4) UNIV = UNIV`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
  X_GEN_TAC `y:real^4` THEN
  EXISTS_TAC `(lambda i. (y:real^4)$i):real^(2,2)finite_sum` THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
           DIMINDEX_4; ARITH]);;

let REAL4_FUBINI_ABSOLUTELY_INTEGRABLE_ALT = prove
 (`!f:real^4->real^P.
     f absolutely_integrable_on (:real^4)
     ==> negligible
          {y:real^2 | ~((\x:real^2. f(vector[x$1; x$2; y$1; y$2]))
                        absolutely_integrable_on (:real^2))} /\
         ((\y:real^2. integral (:real^2)
             (\x:real^2. f(vector[x$1; x$2; y$1; y$2]))) has_integral
          integral (:real^4) f) (:real^2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^4->real^P`; `(:real^(2,2)finite_sum)`; `I:num->num`]
    ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`f:real^4->real^P`; `(:real^(2,2)finite_sum)`; `I:num->num`]
    INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM_2_2; PERMUTES_I; REAL4_TWIZZLE_IMAGE_UNIV]
      THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
  ASM_REWRITE_TAC[REAL4_TWIZZLE_PASTECART]);;

let OPEN_NONZERO_CONTINUOUS_MAP = prove
 (`!e:real^N->real. continuous_map (euclidean,euclideanreal) e
         ==> open {x:real^N | ~(e x = &0)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{x:real^N | ~(e x = &0)} =
                  {x | x IN topspace euclidean /\ e x IN (:real) DIFF {&0}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  IN_DIFF; IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[GSYM REAL_OPEN_IN] THEN
    SIMP_TAC[REAL_OPEN_DIFF; REAL_OPEN_UNIV; REAL_CLOSED_SING]);;

let TORUS_REAL2_HAAR_REAL_INTEGRAL_COORDS =
  let s1_T = `group({g:real^2 | ~(g$1 * g$2 = &0)}, vector[&1; &1]:real^2,
              (\g:real^2. @h:real^2.
                   vector[g$1 * h$1; g$2 * h$2]:real^2 = vector[&1; &1] /\
                   vector[h$1 * g$1; h$2 * g$2]:real^2 = vector[&1; &1]),
              (\(x:real^2) (y:real^2). vector[x$1 * y$1; x$2 * y$2]:real^2))` in
  let s1_diag = `\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2`
      in
  let s1_D = `IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0;
      x$2]]:real^2^2)
                 {x:real^2 | ~(x$1 * x$2 = &0)}` in
  let s1_M0 = `density_measure
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x:real^2. inv(abs(x$1 * x$2)))` in
  let s1_H =
      mk_icomb(mk_icomb(`subgroup_generated:(real^2^2)group->(real^2^2->
      bool)->(real^2^2)group`,
               `general_linear_group real_ring:(real^2^2)group`), s1_D) in
  let s1_top =
      mk_icomb(mk_icomb(`subtopology:(real^2^2)topology->(real^2^2->bool)->(
      real^2^2)topology`,
               `general_linear_topology real_ring
                   euclideanreal:(real^2^2)topology`), s1_D) in
  let s1_P = vsubst [s1_diag,`f:real^2->real^2^2`; s1_D,`d:real^2^2->bool`;
                     s1_M0,`m0:(real^2)measure_space`]
    `pushforward_measure (f:real^2->real^2^2) (d:real^2^2->bool)
        (m0:(real^2)measure_space)` in
  let comp2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                (ISPEC `euclidean:(real^2)topology` CONTINUOUS_MAP_ID)) in
  prove
   (`!(a1:real) (a2:real) (nu:(real^2^2)measure_space).
       ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
       haar_measure
         (subgroup_generated (general_linear_group real_ring)
           (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
         (subtopology (general_linear_topology real_ring euclideanreal)
           (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2})) nu
       ==> ?c. &0 < c /\
               !h:real^2^2->real.
                 borel_measurable_map
                  (subtopology (general_linear_topology real_ring
                                 euclideanreal)
                    (group_centralizer (general_linear_group real_ring)
                      {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),
                   euclidean) (lift o h)
                 ==> (measure_real_integrable nu h <=>
                      measure_real_integrable
                       (restrict_measure lebesgue_measure
                          {x:real^2 | ~(x$1 * x$2 = &0)})
                       (\x. h(vector[vector[x$1; &0]; vector[&0; x$2]]) *
                            inv(abs(x$1 * x$2)))) /\
                     measure_real_integral nu h =
                     c * measure_real_integral
                       (restrict_measure lebesgue_measure
                          {x:real^2 | ~(x$1 * x$2 = &0)})
                       (\x. h(vector[vector[x$1; &0]; vector[&0; x$2]]) *
                            inv(abs(x$1 * x$2)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
    ASM_SIMP_TAC[CENTRALIZER_DIAG_GL2_REAL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [s1_T; s1_H; `subtopology euclidean {x:real^2 | ~(x$1 * x$2 =
        &0)}`;
                   s1_top; s1_diag; s1_M0]
                       HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
    REWRITE_TAC[HAAR_MEASURE_TORUS_REAL2_DENSITY; TORUS_REAL2_DIAG_ISOMORPHISM;
                TORUS_REAL2_DIAG_HOMEOMORPHIC] THEN
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                  DIAG_GL2_REAL_SUBGROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [s1_H; s1_top; `nu:(real^2^2)measure_space`; s1_P]
      HAAR_MEASURE_UNIQUE_BOREL_MULTIPLE) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
         (mk_icomb(mk_icomb(`(homeomorphic_space):(real^2)topology->(
         real^2^2)topology->bool`,
         `subtopology euclidean {x:real^2 | ~(x$1 * x$2 = &0)}`), s1_top))
             MP_TAC THENL
       [REWRITE_TAC[homeomorphic_space] THEN
        MESON_TAC[TORUS_REAL2_DIAG_HOMEOMORPHIC; HOMEOMORPHIC_MAP_MAPS];
        DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP
          HOMEOMORPHIC_SPACE_SECOND_COUNTABILITY) THEN
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:real^2^2->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `measure_carrier(restrict_measure lebesgue_measure
         {x:real^2 | ~(x$1 * x$2 = &0)}) = {x:real^2 | ~(x$1 * x$2 = &0)} /\
      measure_measurable (restrict_measure lebesgue_measure
         {x:real^2 | ~(x$1 * x$2 = &0)}) (lift o (\x. inv(abs(x$1 * x$2))))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `open {x:real^2 | ~(x$1 * x$2 = &0)}` ASSUME_TAC THENL
       [MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp2];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS;
                     IN_ELIM_THM; LEBESGUE_MEASURABLE_OPEN];
        MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_LEBESGUE_CONTINUOUS_OPEN THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM;
                    REAL_ABS_ZERO] THEN
        SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[comp2]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [s1_diag; s1_D; s1_M0] PUSHFORWARD_MEASURE) THEN
    MP_TAC(ISPECL [s1_diag; s1_D; s1_M0; `h:real^2^2->real`]
      MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    MP_TAC(ISPECL [`restrict_measure lebesgue_measure
                      {x:real^2 | ~(x$1 * x$2 = &0)}`;
                   `\x:real^2. inv(abs(x$1 * x$2))`]
      DENSITY_MEASURE_POS) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[IN_ELIM_THM; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN EXISTS_TAC `y:real^2` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN EXISTS_TAC `y:real^2` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [s1_top; s1_P; `nu:(real^2^2)measure_space`; `c:real`;
                   `h:real^2^2->real`]
      BOREL_SCALED_MEASURE_REAL_INTEGRAL_SIGNED) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `topspace(subtopology (general_linear_topology real_ring euclideanreal)
          (IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
            {x:real^2 | ~(x$1 * x$2 = &0)})) =
        IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
            {x:real^2 | ~(x$1 * x$2 = &0)}`
      ASSUME_TAC THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        MATCH_MP_TAC(SET_RULE
          `(s:real^2^2->bool) SUBSET t ==> t INTER s = s`) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                    GENERAL_LINEAR_GROUP_REAL_RING; INVERTIBLE_DET_NZ; DET_2;
                    VECTOR_2] THEN
        REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO];
        ALL_TAC] THEN
      UNDISCH_TAC (mk_icomb(mk_icomb(mk_icomb(`haar_measure:(real^2^2)group->
        (real^2^2)topology->(real^2^2)measure_space->bool`, s1_H), s1_top),
        `nu:(real^2^2)measure_space`)) THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real^2^2->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`restrict_measure lebesgue_measure
                      {x:real^2 | ~(x$1 * x$2 = &0)}`;
                   `\x:real^2. inv(abs(x$1 * x$2))`;
                   `(h:real^2^2->real) o
                    (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]])`]
      MEASURE_REAL_INTEGRAL_DENSITY_POS) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[IN_ELIM_THM; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let BOREL_MEASURABLE_MAP_RIGHT_TRANSLATE_LIFT = prove
 (`!(G:A group) (top:A topology) (w:A->real) (x:A) (s:A->bool).
    topological_group G top /\ borel_measurable_map (top,euclideanreal) w /\
    x IN group_carrier G
    ==> borel_measurable_map (subtopology top s,euclidean)
          (lift o (\t. w(group_mul G t x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\t. (w:A->real)(group_mul G t x)) =
                (lift o w) o (\t. group_mul G t x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `top:A topology` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[topological_group]) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[CONTINUOUS_MAP_LIFT]]);;

let MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE = prove
 (`!(m:A measure_space) (f:A->real).
     ~(measure_real_integral m f = &0) ==> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_real_integral] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* The real numbers are a topological ring, and GL2(R) is a topological      *)
(* group.                                                                    *)

let TOPOLOGICAL_RING_REAL_RING = prove
 (`topological_ring real_ring euclideanreal`,
  REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
              REAL_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG) THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
  (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
   MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
  REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]);;

let TOPOLOGICAL_GROUP_GL2_REAL = prove
 (`topological_group (general_linear_group real_ring:(real^2^2)group)
   (general_linear_topology real_ring euclideanreal)`,
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  REWRITE_TAC[GSYM topological_ring; TOPOLOGICAL_RING_REAL_RING]);;

let SECTION_FN_ON_DIAG_INNER_REAL2 = prove
 (`!a1 a2 (nu:(real^2^2)measure_space) c (d:real^2^2) (f:real^2^2->real^N)
    (w:real^2^2->real) (X:real^2^2).
    (!h. borel_measurable_map
          (subtopology (general_linear_topology real_ring euclideanreal)
            (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),euclidean)
          (lift o h)
         ==> (measure_real_integrable nu h <=>
              measure_real_integrable
                (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                     inv(abs(x$1 * x$2)))) /\
             measure_real_integral nu h =
             c * measure_real_integral
                  (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                  (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                       inv(abs(x$1 * x$2)))) /\
    ~(c = &0) /\
    section_fn_on (general_linear_group real_ring)
      (general_linear_topology real_ring euclideanreal) d nu f w /\
    invertible X /\ ~(f(matrix_inv X ** d ** X) = vec 0)
    ==> measure_real_integrable
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x. w(vector[vector[x$1; &0]; vector[&0; x$2]] ** X) *
               inv(abs(x$1 * x$2))) /\
        measure_real_integral
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x. w(vector[vector[x$1; &0]; vector[&0; x$2]] ** X) *
               inv(abs(x$1 * x$2))) = inv c`,
  REPEAT GEN_TAC THEN ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\t:real^2^2. (w:real^2^2->real)(t ** X)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group real_ring:(real^2^2)group`;
      `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `w:real^2^2->real`; `X:real^2^2`;
      `group_centralizer (general_linear_group real_ring)
         {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}`]
     BOREL_MEASURABLE_MAP_RIGHT_TRANSLATE_LIFT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[section_fn_on]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `X:real^2^2` o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o REWRITE_RULE[section_fn_on]) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE;
                  REAL_ARITH `~(&1 = &0)`];
    MATCH_MP_TAC(REAL_FIELD `~(c = &0) /\ &1 = c * l ==> l = inv c`) THEN
    ASM_REWRITE_TAC[]]);;

let REAL4_TWIZZLE_LINEAR_INJECTIVE = prove
 (`linear (\x:real^(2,2)finite_sum. (lambda i. x$I i):real^4) /\
   (!x y:real^(2,2)finite_sum.
      (lambda i. x$I i):real^4 = (lambda i. y$I i) ==> x = y)`,
  REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
   [SIMP_TAC[linear; CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
             DIMINDEX_4; ARITH]]);;

let REAL4_FUBINI_TONELLI_ALT = prove
 (`!f:real^4->real^P.
     f measurable_on (:real^4)
     ==> (f absolutely_integrable_on (:real^4) <=>
          negligible
           {y:real^2 | ~((\x:real^2. f(vector[x$1; x$2; y$1; y$2]))
                         absolutely_integrable_on (:real^2))} /\
          (\y:real^2. integral (:real^2)
             (\x:real^2. lift(norm(f(vector[x$1; x$2; y$1; y$2])))))
          integrable_on (:real^2))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^4->real^P`; `(:real^(2,2)finite_sum)`; `I:num->num`]
    ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM_2_2; PERMUTES_I; REAL4_TWIZZLE_IMAGE_UNIV]
      THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `\x:real^(2,2)finite_sum. (f:real^4->real^P)((lambda i. x$I
      i):real^4)`
    FUBINI_TONELLI_ALT) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`\x:real^(2,2)finite_sum. (lambda i. x$I i):real^4`;
                   `f:real^4->real^P`; `(:real^(2,2)finite_sum)`]
      MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DIMINDEX_FINITE_SUM_2_2] THEN
      CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[REAL4_TWIZZLE_LINEAR_INJECTIVE];
      REWRITE_TAC[REAL4_TWIZZLE_IMAGE_UNIV; o_DEF] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL4_TWIZZLE_PASTECART]]);;

let RING_MAT2_REAL_VECTOR = prove
 (`!a b c d. ring_mat2 a b c d = vector[vector[a; b]; vector[c; d]]:real^2^2`,
  SIMP_TAC[CART_EQ; ring_mat2; LAMBDA_BETA; DIMINDEX_2; FORALL_2; VECTOR_2;
           ARITH]);;

let SPLIT_CHART_FACTOR_REAL2 = prove
 (`!a1 a2 p1 p2 t u.
     ~(p1 * p2 = &0)
     ==> ring_mat2 p1 (p1 * u) (&0) p2 **
         ring_mat2 (cos t) (--sin t) (sin t) (cos t) =
         vector[vector[p1; &0]; vector[&0; p2]] **
         ring_mat2 (&1) u (&0) (&1) **
         ring_mat2 (cos t) (--sin t) (sin t) (cos t) /\
         matrix_inv(ring_mat2 p1 (p1 * u) (&0) p2 **
                    ring_mat2 (cos t) (--sin t) (sin t) (cos t)) **
         vector[vector[a1; &0]; vector[&0; a2]] **
         ring_mat2 p1 (p1 * u) (&0) p2 **
         ring_mat2 (cos t) (--sin t) (sin t) (cos t) =
         ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
         ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
         ring_mat2 (cos t) (--sin t) (sin t) (cos t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; RING_MAT2_REAL_VECTOR; matrix_mul; LAMBDA_BETA;
             DIMINDEX_2; FORALL_2; SUM_2; VECTOR_2; ARITH] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM RING_MAT2_REAL_VECTOR] THEN
    ASM_SIMP_TAC[KS_CONJ_DIAG_REAL2]]);;

let CONTINUOUS_MAP_REAL4_INTO_GL2 =
  let ctac561 =
    REWRITE_TAC[real_div] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL ORELSE
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB ORELSE
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG ORELSE
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV ORELSE
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT ORELSE
      CONJ_TAC) THEN
      ASM_SIMP_TAC[] in
  prove
 (`!(top:B topology) (g:B->real^4).
     continuous_map (top,euclidean) g /\
     (!x. x IN topspace top ==> ~(g x$1 * g x$4 - g x$2 * g x$3 = &0))
     ==> continuous_map (top,general_linear_topology real_ring euclideanreal)
           (\x. vector[vector[g x$1; g x$2]; vector[g x$3; g x$4]]:real^2^2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `dd = \x. (g:B->real^4) x$1 * g x$4 - g x$2 * g x$3` THEN
  SUBGOAL_THEN
   `!x. x IN topspace top
        ==> ring_matrix_inv real_ring
              (vector[vector[(g:B->real^4) x$1; g x$2];
                      vector[g x$3; g x$4]]:real^2^2) =
            vector[vector[g x$4 / dd x; --(g x$2) / dd x];
                   vector[--(g x$3) / dd x; g x$1 / dd x]]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "dd" THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_INV_REAL_RING o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; mat; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
             SUM_2; VECTOR_2; ARITH] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:B topology`; `real_ring`; `euclideanreal`;
    `\x. vector[vector[(g:B->real^4) x$1; g x$2];
                vector[g x$3; g x$4]]:real^2^2`]
    CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM; DIMINDEX_2] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN (ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[VECTOR_2] THEN ctac561;
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x. (vector[vector[(g:B->real^4) x$4 / dd x; --(g x$2) / dd x];
                  vector[--(g x$3) / dd x; g x$1 / dd x]]:real^2^2)$i$j` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN EXPAND_TAC "dd" THEN ctac561]));;

let SPLIT_CHART_CONTINUOUS_MAP_GL2 = prove
 (`!s. s SUBSET {p:real^4 | ~(p$1 * p$2 = &0)}
       ==> continuous_map
            (subtopology euclidean s,
             general_linear_topology real_ring euclideanreal)
            (\p:real^4. vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                      p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                               vector[p$2 * sin(p$3); p$2 * cos(p$3)]]
                        :real^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subtopology euclidean (s:real^4->bool)`;
    `\x:real^4. vector[x$1 * cos(x$3) + x$1 * x$4 * sin(x$3);
                       x$1 * x$4 * cos(x$3) - x$1 * sin(x$3);
                       x$2 * sin(x$3); x$2 * cos(x$3)]:real^4`]
   CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
  REWRITE_TAC[VECTOR_4; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `p:real^4` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    REWRITE_TAC[differentiable] THEN
    MESON_TAC[SPLIT_PRODUCT_REAL4_HAS_DERIVATIVE];
    X_GEN_TAC `p:real^4` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^4` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN CONV_TAC REAL_RING]);;

let SPLIT_CHART_SECTION_INTEGRAND_MEASURABLE = prove
 (`!(w:real^2^2->real) (h:real^2^2->real^N).
     borel_measurable_map (general_linear_topology real_ring
         euclideanreal,euclideanreal) w /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
         h
     ==> (\p:real^4.
            if p IN {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}
            then inv(abs(p$1 * p$2)) % (w (vector[vector[p$1 * cos(p$3) + p$1 *
                p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) % h
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))
            else vec 0) measurable_on (:real^4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
  ABBREV_TAC
   `D = {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}` THEN
  SUBGOAL_THEN `open(D:real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    SUBGOAL_THEN
     `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
      {p | ~(p$1 * p$2 = &0)} INTER {p | p$3 > &0} INTER {p | p$3 < pi}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `D SUBSET {p:real^4 | ~(p$1 * p$2 = &0)}` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN] THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
    SUBGOAL_THEN `(\p:real^4. lift(inv(abs(p$1 * p$2)))) =
                  lift o (\p. inv(abs(p$1 * p$2)))` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[CONTINUOUS_MAP_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN; CONTINUOUS_ON_ID];
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; REAL_ABS_ZERO] THEN
      ASM SET_TAC[]];
    MATCH_MP_TAC MEASURABLE_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_IMP_MEASURABLE_ON THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN] THEN
      W(MP_TAC o PART_MATCH (rand o rand)
        BOREL_MEASURABLE_MAP_EUCLIDEAN_SUBTOPOLOGY o snd) THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(\p:real^4. lift(w (vector[vector[p$1 * cos(p$3) + p$1 *
          p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))) = (lift o w) o
                (\p. (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology real_ring
          euclideanreal:(real^2^2)topology` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        ASM_SIMP_TAC[SPLIT_CHART_CONTINUOUS_MAP_GL2];
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
        EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        REWRITE_TAC[CONTINUOUS_MAP_LIFT]];
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN] THEN
      REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      SUBGOAL_THEN `(\p:real^4. (h:real^2^2->real^N) (vector[vector[p$1 *
          cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)) = h o (\p.
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology real_ring
          euclideanreal:(real^2^2)topology` THEN
      ASM_SIMP_TAC[SPLIT_CHART_CONTINUOUS_MAP_GL2]]]);;

let REAL_FROBENIUS_SHEAR_BOUND = prove
 (`!e11 e12 e21 e22 a1 a2 u b.
     e11 pow 2 + e12 pow 2 + e21 pow 2 + e22 pow 2 =
     a1 pow 2 + a2 pow 2 + ((a1 - a2) * u) pow 2 /\
     abs e11 <= b /\ abs e12 <= b /\ abs e21 <= b /\ abs e22 <= b /\
     ~(a1 = a2)
     ==> abs u <= (&2 * b) / abs(a1 - a2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs(a1 - a2)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs u * abs(a1 - a2) = abs((a1 - a2) * u) /\
                &2 * b = abs(&2 * b)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
  SUBGOAL_THEN `!e. abs e <= b ==> e pow 2 <= b pow 2` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e11 pow 2 <= b pow 2 /\ e12 pow 2 <= b pow 2 /\
                e21 pow 2 <= b pow 2 /\ e22 pow 2 <= b pow 2` MP_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `a1:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `a2:real` REAL_LE_POW_2) THEN
  REWRITE_TAC[REAL_ARITH `(&2 * b) pow 2 = &4 * b pow 2`] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC);;

let SPLIT_CONJ_FROBENIUS_REAL2 = prove
 (`!a1 a2 t u.
     (ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
      ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
      ring_mat2 (cos t) (--sin t) (sin t) (cos t))$1$1 pow 2 +
     (ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
      ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
      ring_mat2 (cos t) (--sin t) (sin t) (cos t))$1$2 pow 2 +
     (ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
      ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
      ring_mat2 (cos t) (--sin t) (sin t) (cos t))$2$1 pow 2 +
     (ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
      ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
      ring_mat2 (cos t) (--sin t) (sin t) (cos t))$2$2 pow 2 =
     a1 pow 2 + a2 pow 2 + ((a1 - a2) * u) pow 2`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ring_mat2; matrix_mul; LAMBDA_BETA; DIMINDEX_2; SUM_2; ARITH] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let SPLIT_CONJ_SUPPORT_BOUNDED_REAL2 = prove
 (`!a1 a2 (c:real^2^2->bool).
     ~(a1 = a2) /\
     compact_in (general_linear_topology real_ring euclideanreal) c
     ==> ?uu. !t u. (ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
                     ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
                     ring_mat2 (cos t) (--sin t) (sin t) (cos t)) IN c
                    ==> abs u <= uu`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> ?b. !m:real^2^2. m IN c ==> abs(m$i$j) <= b`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `euclideanreal`; `\m:real^2^2. m$i$j`; `c:real^2^2->bool`]
     IMAGE_COMPACT_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(INST_TYPE [`:2`,`:N`]
       (ISPECL [`real_ring`; `euclideanreal`; `i:num`; `j:num`]
        CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; DIMINDEX_2];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
                real_bounded; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`1`;`1`] th) THEN
    MP_TAC(SPECL [`1`;`2`] th) THEN MP_TAC(SPECL [`2`;`1`] th) THEN
    MP_TAC(SPECL [`2`;`2`] th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b22:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b21:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b12:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b11:real`) THEN
  EXISTS_TAC `(&2 * (abs b11 + abs b12 + abs b21 + abs b22)) / abs(a1 - a2)`
      THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_FROBENIUS_SHEAR_BOUND THEN
  ABBREV_TAC
   `m = ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
        ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
        ring_mat2 (cos t) (--sin t) (sin t) (cos t)` THEN
  MAP_EVERY EXISTS_TAC
   [`(m:real^2^2)$1$1`; `(m:real^2^2)$1$2`; `(m:real^2^2)$2$1`;
    `(m:real^2^2)$2$2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[SPLIT_CONJ_FROBENIUS_REAL2];
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `m:real^2^2` o
      check (is_forall o concl))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let SPLIT_CONJ_CONTINUOUS_REAL2 = prove
 (`!a1 a2 (f:real^2^2->real^N).
     ~(a1 * a2 = &0) /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
         f
     ==> (\y:real^2. f(ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1))
         **
                     ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
                     ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))))
         continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN; SUBTOPOLOGY_UNIV] THEN
  ABBREV_TAC
   `xc = \y:real^2. vector[vector[cos(y$1) + y$2 * sin(y$1);
                                  y$2 * cos(y$1) - sin(y$1)];
                           vector[sin(y$1); cos(y$1)]]:real^2^2` THEN
  SUBGOAL_THEN
   `continuous_map (euclidean,general_linear_topology real_ring euclideanreal)
      (xc:real^2->real^2^2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`euclidean:(real^2)topology`;
      `subtopology euclidean {p:real^4 | ~(p$1 * p$2 = &0)}`;
      `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `\y:real^2. vector[&1; &1; y$1; y$2]:real^4`;
      `\p:real^4. vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                         vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2`]
     CONTINUOUS_MAP_COMPOSE) THEN
    EXPAND_TAC "xc" THEN REWRITE_TAC[o_DEF; VECTOR_4; REAL_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM; VECTOR_4] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4; CONTINUOUS_MAP_CONST;
        TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      MATCH_MP_TAC SPLIT_CHART_CONTINUOUS_MAP_GL2 THEN
      REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. invertible((xc:real^2->real^2^2) y)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "xc" THEN
    REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
    MP_TAC(SPEC `(y:real^2)$1` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^2. ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
               ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
               ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)) =
               group_mul (general_linear_group real_ring)
                 (group_inv (general_linear_group real_ring) (xc y))
                 (group_mul (general_linear_group real_ring)
                    (ring_mat2 a1 (&0) (&0) a2) (xc y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING] THEN
    SUBGOAL_THEN
     `(xc:real^2->real^2^2) y =
      ring_mat2 (&1) (y$2) (&0) (&1) **
      ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))`
    SUBST1_TAC THENL
     [EXPAND_TAC "xc" THEN
      SIMP_TAC[CART_EQ; RING_MAT2_REAL_VECTOR; matrix_mul; LAMBDA_BETA;
               DIMINDEX_2; FORALL_2; SUM_2; VECTOR_2; ARITH] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[SECTION_CONJ_DIAG_REAL2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:real^2. (f:real^2^2->real^N)
       (group_mul (general_linear_group real_ring)
          (group_inv (general_linear_group real_ring) (xc y))
          (group_mul (general_linear_group real_ring)
             (ring_mat2 a1 (&0) (&0) a2) (xc y)))) =
    f o (\y. group_mul (general_linear_group real_ring)
          (group_inv (general_linear_group real_ring) (xc y))
          (group_mul (general_linear_group real_ring)
             (ring_mat2 a1 (&0) (&0) a2) (xc y)))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology real_ring
      euclideanreal:(real^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_REAL_VECTOR; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let SPLIT_CONJ_INVERTIBLE_REAL2 = prove
 (`!a1 a2 t u.
     ~(a1 * a2 = &0)
     ==> invertible(ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
                    ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
                    ring_mat2 (cos t) (--sin t) (sin t) (cos t))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INVERTIBLE_MATRIX_MUL; INVERTIBLE_DET_NZ; DET_2;
              RING_MAT2_REAL_VECTOR; VECTOR_2] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(a1 * a2 = &0)` THEN CONV_TAC REAL_RING);;

let SPLIT_CONJ_STRIP_ABSOLUTELY_INTEGRABLE = prove
 (`!a1 a2 (f:real^2^2->real^N).
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
         f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {g | ~(f g = vec 0)})
     ==> (\y:real^2.
            if y IN {y:real^2 | &0 < y$1 /\ y$1 < pi}
            then f(ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
                   ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
                   ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))
            else vec 0) absolutely_integrable_on (:real^2)`,
  REPEAT GEN_TAC THEN ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`;
    `general_linear_topology real_ring euclideanreal closure_of
       {g:real^2^2 | ~((f:real^2^2->real^N) g = vec 0)}`]
    SPLIT_CONJ_SUPPORT_BOUNDED_REAL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `uu:real`) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->real^N`]
    SPLIT_CONJ_CONTINUOUS_REAL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `s = {y:real^2 | &0 < y$1 /\ y$1 < pi}` THEN
  SUBGOAL_THEN `open(s:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    SUBGOAL_THEN `{y:real^2 | &0 < y$1 /\ y$1 < pi} =
                  {y | y$1 > &0} INTER {y | y$1 < pi}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  ABBREV_TAC `b = interval[vector[&0; --uu]:real^2, vector[pi; uu]]` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE) THEN
  EXISTS_TAC
   `\y:real^2. if y IN s INTER b
              then (f:real^2^2->real^N)
                   (ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
                    ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
                    ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))
              else vec 0` THEN
  EXISTS_TAC `{}:real^2->bool` THEN
  REWRITE_TAC[NEGLIGIBLE_EMPTY; IN_DIFF; NOT_IN_EMPTY; IN_UNIV] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `b:real^2->bool` THEN REWRITE_TAC[INTER_SUBSET] THEN
    EXPAND_TAC "b" THEN
    SIMP_TAC[LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_OPEN;
             LEBESGUE_MEASURABLE_INTERVAL; ASSUME `open(s:real^2->bool)`] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_INTER] THEN
  ASM_CASES_TAC `(y:real^2) IN s` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN EXPAND_TAC "b" THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM;
                 SPLIT_CONJ_INVERTIBLE_REAL2];
    ALL_TAC] THEN
  UNDISCH_TAC `(y:real^2) IN s` THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let MEASURE_INTEGRAL_LIFT_REAL = prove
 (`!(m:A measure_space) (g:A->real).
     (measure_integrable m (lift o g) <=> measure_real_integrable m g) /\
     measure_integral m (lift o g) = lift(measure_real_integral m g)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:A. (lift o g) x$1) = g` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (lift o (g:A->real)) <=>
                measure_real_integrable m g` ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; DIMINDEX_1;
                ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`; FORALL_UNWIND_THM2]
                    THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN
  COND_CASES_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_1; FORALL_1; LIFT_COMPONENT] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th -> REWRITE_TAC[measure_real_integral; th]) THEN
    REWRITE_TAC[LIFT_NUM]]);;

let SECTION_FN_ON_SPLIT_SLICE_REAL2 = prove
 (`!a1 a2 (nu:(real^2^2)measure_space) c (f:real^2^2->real^N)
    (w:real^2^2->real) t u.
    (!h. borel_measurable_map
          (subtopology (general_linear_topology real_ring euclideanreal)
            (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),euclidean)
          (lift o h)
         ==> (measure_real_integrable nu h <=>
              measure_real_integrable
                (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                     inv(abs(x$1 * x$2)))) /\
             measure_real_integral nu h =
             c * measure_real_integral
                  (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                  (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                       inv(abs(x$1 * x$2)))) /\
    ~(c = &0) /\
    section_fn_on (general_linear_group real_ring)
      (general_linear_topology real_ring euclideanreal)
      (vector[vector[a1; &0]; vector[&0; a2]]) nu f w /\
    ~(f(ring_mat2 (cos t) (sin t) (--sin t) (cos t) **
        ring_mat2 a1 ((a1 - a2) * u) (&0) a2 **
        ring_mat2 (cos t) (--sin t) (sin t) (cos t)) = vec 0)
    ==> (\x:real^2. if x IN {x:real^2 | ~(x$1 * x$2 = &0)}
                   then lift(w(vector[vector[x$1; &0]; vector[&0; x$2]] **
                               ring_mat2 (&1) u (&0) (&1) **
                               ring_mat2 (cos t) (--sin t) (sin t) (cos t)) *
                             inv(abs(x$1 * x$2)))
                   else vec 0) absolutely_integrable_on (:real^2) /\
        integral (:real^2)
         (\x:real^2. if x IN {x:real^2 | ~(x$1 * x$2 = &0)}
                    then lift(w(vector[vector[x$1; &0]; vector[&0; x$2]] **
                                ring_mat2 (&1) u (&0) (&1) **
                                ring_mat2 (cos t) (--sin t) (sin t) (cos t)) *
                              inv(abs(x$1 * x$2)))
                    else vec 0) = lift(inv c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`; `c:real`;
    `vector[vector[a1; &0]; vector[&0; a2]]:real^2^2`;
    `f:real^2^2->real^N`; `w:real^2^2->real`;
    `ring_mat2 (&1) u (&0) (&1) **
     ring_mat2 (cos t) (--sin t) (sin t) (cos t)`]
   SECTION_FN_ON_DIAG_INNER_REAL2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INVERTIBLE_MATRIX_MUL; INVERTIBLE_DET_NZ; DET_2;
                  RING_MAT2_REAL_VECTOR; VECTOR_2] THEN
      MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
      REWRITE_TAC[GSYM RING_MAT2_REAL_VECTOR; SECTION_CONJ_DIAG_REAL2] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `g = \x:real^2. (w:real^2^2->real)(vector[vector[x$1; &0];
      vector[&0; x$2]] **
                    ring_mat2 (&1) u (&0) (&1) **
                    ring_mat2 (cos t) (--sin t) (sin t) (cos t)) *
                  inv(abs(x$1 * x$2))` THEN
  SUBGOAL_THEN `!x:real^2. (w:real^2^2->real)(vector[vector[x$1; &0];
      vector[&0; x$2]] **
                    ring_mat2 (&1) u (&0) (&1) **
                    ring_mat2 (cos t) (--sin t) (sin t) (cos t)) *
                  inv(abs(x$1 * x$2)) = (g:real^2->real) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lebesgue_measurable {x:real^2 | ~(x$1 * x$2 = &0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN `(\x:real^2. lift((g:real^2->real) x)) = lift o g`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`{x:real^2 | ~(x$1 * x$2 = &0)}`; `lift o (g:real^2->real)`]
    MEASURE_INTEGRAL_RESTRICT_LEBESGUE) THEN
  ASM_REWRITE_TAC[MEASURE_INTEGRAL_LIFT_REAL] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SPLIT_CHART_SECTION_POINTWISE = prove
 (`!a1 a2 (w:real^2^2->real) (f:real^2^2->real^N) (x:real^2) (y:real^2).
     (if ~(x$1 * x$2 = &0) /\ &0 < y$1 /\ y$1 < pi
      then inv(abs(x$1 * x$2)) %
           (w(vector[vector[x$1 * cos(y$1) + x$1 * y$2 * sin(y$1);
                            x$1 * y$2 * cos(y$1) - x$1 * sin(y$1)];
                     vector[x$2 * sin(y$1); x$2 * cos(y$1)]]) %
            f(matrix_inv(vector[vector[x$1 * cos(y$1) + x$1 * y$2 * sin(y$1);
                                       x$1 * y$2 * cos(y$1) - x$1 * sin(y$1)];
                                vector[x$2 * sin(y$1); x$2 * cos(y$1)]]
                         :real^2^2) **
              (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) **
              vector[vector[x$1 * cos(y$1) + x$1 * y$2 * sin(y$1);
                            x$1 * y$2 * cos(y$1) - x$1 * sin(y$1)];
                     vector[x$2 * sin(y$1); x$2 * cos(y$1)]]))
      else vec 0) =
     (if y IN {y:real^2 | &0 < y$1 /\ y$1 < pi}
      then drop(if x IN {x:real^2 | ~(x$1 * x$2 = &0)}
                then lift(w(vector[vector[x$1; &0]; vector[&0; x$2]] **
                            ring_mat2 (&1) (y$2) (&0) (&1) **
                            ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1))
                                      (cos(y$1))) *
                          inv(abs(x$1 * x$2)))
                else vec 0) %
           f(ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
             ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
             ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))
      else vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `&0 < (y:real^2)$1 /\ y$1 < pi` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:real^2)$1 * x$2 = &0` THEN
  ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; LIFT_DROP] THEN
  MP_TAC(SPEC `vector[(x:real^2)$1; x$2; (y:real^2)$1; y$2]:real^4`
    KS_CHART_MATRIX_REAL4) THEN
  REWRITE_TAC[VECTOR_4] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `(x:real^2)$1`; `(x:real^2)$2`;
                `(y:real^2)$1`; `(y:real^2)$2`] SPLIT_CHART_FACTOR_REAL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN
                       REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let CONJ_CONTINUOUS_MAP_GL2_REAL = prove
 (`!(f:real^2^2->real^N) (d:real^2^2).
     invertible d /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
         f
     ==> continuous_map
          (general_linear_topology real_ring euclideanreal,euclidean)
          (\g. f(matrix_inv g ** d ** g))`,
  REPEAT GEN_TAC THEN ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(f:real^2^2->real^N) o
    (\g. group_mul (general_linear_group real_ring)
           (group_inv (general_linear_group real_ring) g)
           (group_mul (general_linear_group real_ring) d g))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology real_ring
      euclideanreal:(real^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM]]);;

let ABSOLUTELY_INTEGRABLE_DROP_VMUL = prove
 (`!(g:real^M->real^1) (v:real^N) s.
     g absolutely_integrable_on s
     ==> (\x. drop(g x) % v) absolutely_integrable_on s /\
         integral s (\x. drop(g x) % v) = drop(integral s g) % v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:real^M. drop((g:real^M->real^1) x) % (v:real^N)) =
                (\z. drop z % v) o g` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `linear(\z:real^1. drop z % (v:real^N))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_LINEAR; INTEGRAL_LINEAR;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

let SPLIT_CHART_SECTION_ABSOLUTELY_INTEGRABLE = prove
 (`!a1 a2 (nu:(real^2^2)measure_space) c (f:real^2^2->real^N)
    (w:real^2^2->real).
    (!h. borel_measurable_map
          (subtopology (general_linear_topology real_ring euclideanreal)
            (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),euclidean)
          (lift o h)
         ==> (measure_real_integrable nu h <=>
              measure_real_integrable
                (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                     inv(abs(x$1 * x$2)))) /\
             measure_real_integral nu h =
             c * measure_real_integral
                  (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                  (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                       inv(abs(x$1 * x$2)))) /\
    ~(c = &0) /\
    section_fn_on (general_linear_group real_ring)
      (general_linear_topology real_ring euclideanreal)
      (vector[vector[a1; &0]; vector[&0; a2]]) nu f w /\
    ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
    continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
        f /\
    compact_in (general_linear_topology real_ring euclideanreal)
        (general_linear_topology real_ring euclideanreal closure_of {g | ~(f g
        = vec 0)})
    ==> (\p:real^4.
           if p IN {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}
           then inv(abs(p$1 * p$2)) %
                (w (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) % f(matrix_inv
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) **
                (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) **
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)))
           else vec 0) absolutely_integrable_on (:real^4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPEC (lhand w) REAL4_FUBINI_TONELLI_ALT)) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`w:real^2^2->real`;
      `\g:real^2^2. (f:real^2^2->real^N)(matrix_inv g ** (vector[vector[a1;
          &0]; vector[&0; a2]]:real^2^2) ** g)`]
      SPLIT_CHART_SECTION_INTEGRAND_MEASURABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[section_fn_on]) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONJ_CONTINUOUS_MAP_GL2_REAL THEN
      ASM_REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_4] THEN
  REWRITE_TAC[SPLIT_CHART_SECTION_POINTWISE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `!x:real^2^2. &0 <= (w:real^2^2->real) x` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[section_fn_on]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY] `(s:real^2->bool) = {} ==> negligible
       s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:real^2` THEN
    ASM_CASES_TAC `&0 < (y:real^2)$1 /\ y$1 < pi` THEN
    ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_0] THEN
    ASM_CASES_TAC `(f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
        (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; ABSOLUTELY_INTEGRABLE_0] THEN
    MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
      `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`;
      `(y:real^2)$1`; `(y:real^2)$2`] SECTION_FN_ON_SPLIT_SLICE_REAL2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[ABSOLUTELY_INTEGRABLE_DROP_VMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_EQ THEN
  EXISTS_TAC `\y:real^2. inv c % lift(norm(if &0 < y$1 /\ y$1 < pi
                                          then (f:real^2^2->real^N) (ring_mat2
                                    (cos((y:real^2)$1)) (sin(y$1)) (--sin(y$1))
                                    (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))
                                          else vec 0))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_UNIV] THEN
    ASM_CASES_TAC `&0 < (y:real^2)$1 /\ y$1 < pi` THEN
    ASM_REWRITE_TAC[NORM_0; LIFT_NUM; INTEGRAL_0; VECTOR_MUL_RZERO] THEN
    ASM_CASES_TAC `(f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
        (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; NORM_0; LIFT_NUM; INTEGRAL_0] THEN
    MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
      `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`;
      `(y:real^2)$1`; `(y:real^2)$2`] SECTION_FN_ON_SPLIT_SLICE_REAL2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:real^2. lift(norm(drop (if ~(x$1 * x$2 = &0)
          then lift((w:real^2^2->real)
                 (vector[vector[x$1; &0]; vector[&0; x$2]] **
                  ring_mat2 (&1) ((y:real^2)$2) (&0) (&1) **
                  ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) *
               inv(abs(x$1 * x$2)))
          else vec 0) % (f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
              (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))))) =
                 drop (if ~(x$1 * x$2 = &0)
          then lift((w:real^2^2->real)
                 (vector[vector[x$1; &0]; vector[&0; x$2]] **
                  ring_mat2 (&1) ((y:real^2)$2) (&0) (&1) **
                  ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) *
               inv(abs(x$1 * x$2)))
          else vec 0) % lift(norm((f:real^2^2->real^N) (ring_mat2
              (cos((y:real^2)$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `x:real^2` THEN REWRITE_TAC[NORM_MUL; GSYM LIFT_CMUL] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_ABS_REFL] THEN COND_CASES_TAC THEN
      REWRITE_TAC[DROP_VEC; LIFT_DROP; REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_ABS_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_DROP_VMUL; LIFT_DROP];
    MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
    MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->real^N`]
      SPLIT_CONJ_STRIP_ABSOLUTELY_INTEGRABLE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let SPLIT_CHART_SECTION_INTEGRAL = prove
 (`!a1 a2 (nu:(real^2^2)measure_space) c (f:real^2^2->real^N)
    (w:real^2^2->real).
    (!h. borel_measurable_map
          (subtopology (general_linear_topology real_ring euclideanreal)
            (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),euclidean)
          (lift o h)
         ==> (measure_real_integrable nu h <=>
              measure_real_integrable
                (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                     inv(abs(x$1 * x$2)))) /\
             measure_real_integral nu h =
             c * measure_real_integral
                  (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                  (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                       inv(abs(x$1 * x$2)))) /\
    ~(c = &0) /\
    section_fn_on (general_linear_group real_ring)
      (general_linear_topology real_ring euclideanreal)
      (vector[vector[a1; &0]; vector[&0; a2]]) nu f w /\
    ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
    continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
        f /\
    compact_in (general_linear_topology real_ring euclideanreal)
        (general_linear_topology real_ring euclideanreal closure_of {g | ~(f g
        = vec 0)})
    ==> integral (:real^4) (\p:real^4.
           if p IN {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}
           then inv(abs(p$1 * p$2)) %
                (w (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) % f(matrix_inv
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) **
                (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) **
                (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)))
           else vec 0)  =
        inv c % integral (:real^2)
          (\y:real^2. if &0 < y$1 /\ y$1 < pi
                      then (f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
                          (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
    `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`]
    SPLIT_CHART_SECTION_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL4_FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_4] THEN
  REWRITE_TAC[SPLIT_CHART_SECTION_POINTWISE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!y:real^2. integral (:real^2)
      (\x:real^2. if &0 < y$1 /\ y$1 < pi
                  then drop (if ~(x$1 * x$2 = &0)
          then lift((w:real^2^2->real)
                 (vector[vector[x$1; &0]; vector[&0; x$2]] **
                  ring_mat2 (&1) ((y:real^2)$2) (&0) (&1) **
                  ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) *
               inv(abs(x$1 * x$2)))
          else vec 0) % (f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
              (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) else vec 0) =
      inv c % (if &0 < y$1 /\ y$1 < pi then f (ring_mat2 (cos((y:real^2)$1))
          (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `y:real^2` THEN
    ASM_CASES_TAC `&0 < (y:real^2)$1 /\ y$1 < pi` THEN
    ASM_REWRITE_TAC[INTEGRAL_0; VECTOR_MUL_RZERO] THEN
    ASM_CASES_TAC `(f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
        (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; INTEGRAL_0] THEN
    MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
      `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`;
      `(y:real^2)$1`; `(y:real^2)$2`] SECTION_FN_ON_SPLIT_SLICE_REAL2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_DROP_VMUL; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_CMUL THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->real^N`]
    SPLIT_CONJ_STRIP_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let REAL2_FUBINI_ABSOLUTELY_INTEGRABLE = prove
 (`!f:real^2->real^P.
     f absolutely_integrable_on (:real^2)
     ==> negligible
          {t:real^1 | ~((\u:real^1. f(vector[drop t; drop u]))
                        absolutely_integrable_on (:real^1))} /\
         ((\t:real^1. integral (:real^1)
             (\u:real^1. f(vector[drop t; drop u]))) has_integral
          integral (:real^2) f) (:real^1)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(t:real^1) (u:real^1).
       (lambda i. (pastecart t u)$I i):real^2 = vector[drop t; drop u]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; ARITH;
             I_THM; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; drop] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `dimindex(:(1,1)finite_sum) = dimindex(:2)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$I i):real^2) UNIV = UNIV`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
    X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `(lambda i. (y:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2->real^P`; `(:real^(1,1)finite_sum)`; `I:num->num`]
    ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`f:real^2->real^P`; `(:real^(1,1)finite_sum)`; `I:num->num`]
    INTEGRAL_TWIZZLE_EQ) THEN
  ASM_REWRITE_TAC[PERMUTES_I] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[]);;

let BOREL_MEASURABLE_MAP_EUCLIDEAN_COMPONENTWISE = prove
 (`!top (f:A->real^N).
        borel_measurable_map (top,euclidean) f <=>
        !i. 1 <= i /\ i <= dimindex(:N)
            ==> borel_measurable_map (top,euclideanreal) (\x. f x$i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. (f:A->real^N) x$i) = (\v:real^N. v$i) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; TOPSPACE_EUCLIDEAN; IN_UNIV;
              TOPSPACE_EUCLIDEANREAL] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM OPEN_IN] THEN
  X_GEN_TAC `c:real^N->bool` THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (el 0 (CONJUNCTS OPEN_COUNTABLE_UNION_OPEN_INTERVALS))) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(real^N->bool)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ (f:A->real^N) x IN UNIONS D} =
    UNIONS (IMAGE (\k. {x | x IN topspace top /\ f x IN k}) D)`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_UNIONS THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `k:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a b:real^N. k = interval(a,b)`
   (CHOOSE_THEN (CHOOSE_THEN SUBST1_TAC)) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ (f:A->real^N) x IN interval(a,b)} =
    INTERS (IMAGE (\i. {x | x IN topspace top /\
                            f x$i IN real_interval(a$i,b$i)})
                  (1..dimindex(:N)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_IMAGE; IN_ELIM_THM; IN_NUMSEG;
                IN_INTERVAL; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; DIMINDEX_GE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_INTERS THEN
  SIMP_TAC[COUNTABLE_IMAGE; FINITE_IMP_COUNTABLE; FINITE_NUMSEG;
           IMAGE_EQ_EMPTY; NUMSEG_EMPTY; FORALL_IN_IMAGE; IN_NUMSEG;
           NOT_LT; DIMINDEX_GE_1] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL]);;

let BOREL_MEASURABLE_MAP_REAL_MUL = prove
 (`!top (f:A->real) (g:A->real).
        borel_measurable_map (top,euclideanreal) f /\
        borel_measurable_map (top,euclideanreal) g
        ==> borel_measurable_map (top,euclideanreal) (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (f:A->real) x * g x) =
    (\v:real^2. v$1 * v$2) o (\x. vector[f x; g x])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^2)topology` THEN CONJ_TAC THENL
   [REWRITE_TAC[BOREL_MEASURABLE_MAP_EUCLIDEAN_COMPONENTWISE; DIMINDEX_2] THEN
    REWRITE_TAC[ARITH_RULE `1 <= (i:num) /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID]]);;

let BOREL_MEASURABLE_MAP_VECTOR_MUL = prove
 (`!top (w:A->real) (h:A->real^N).
        borel_measurable_map (top,euclideanreal) w /\
        borel_measurable_map (top,euclidean) h
        ==> borel_measurable_map (top,euclidean) (\x. w x % h x)`,
  REWRITE_TAC[BOREL_MEASURABLE_MAP_EUCLIDEAN_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_MUL THEN ASM_SIMP_TAC[]);;

let SPLIT_STRIP_INTEGRAL_ITERATED = prove
 (`!a1 a2 (f:real^2^2->real^N).
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     continuous_map
       (general_linear_topology real_ring euclideanreal,euclidean) f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {g | ~(f g = vec 0)})
     ==> integral (:real^2)
          (\y:real^2.
            if &0 < y$1 /\ y$1 < pi
            then f(ring_mat2 (cos(y$1)) (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
                   ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
                   ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1)))
            else vec 0) =
         integral (interval[lift(&0),lift pi])
          (\th:real^1. integral (:real^1)
            (\x:real^1. f(ring_mat2 (cos(drop th)) (sin(drop th))
                            (--(sin(drop th))) (cos(drop th)) **
               ring_mat2 a1 ((a1 - a2) * drop x) (&0) a2 **
               ring_mat2 (cos(drop th)) (--(sin(drop th)))
                         (sin(drop th)) (cos(drop th)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->real^N`]
    SPLIT_CONJ_STRIP_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP REAL2_FUBINI_ABSOLUTELY_INTEGRABLE)
      THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[VECTOR_2; GSYM INTEGRAL_OPEN_INTERVAL] THEN
  W(fun (asl,w) -> let r = rand w in
     MP_TAC(ISPECL [rand r; rand(rator r)] INTEGRAL_RESTRICT_UNIV)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; LIFT_DROP] THEN
  X_GEN_TAC `t:real^1` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INTEGRAL_0]);;

let CONTINUOUS_BAND_SLICES_INTEGRABLE = prove
 (`!(g:real^2->real^N) bb (a:real^1) (b:real^1).
     g continuous_on (:real^2) /\
     (!y:real^2. ~(g y = vec 0) ==> abs(y$2) <= bb)
     ==> (!t:real^1. (\u:real^1. g(vector[drop t; drop u]))
                     integrable_on (:real^1)) /\
         (\t:real^1. integral (:real^1) (\u:real^1. g(vector[drop t; drop u])))
         integrable_on interval[a,b]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real^1. (\u:real^1. (g:real^2->real^N)(vector[drop t; drop u]))
               continuous_on (:real^1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
      SIMP_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_DROP; CONTINUOUS_ON_CONST;
               CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN
    SUBGOAL_THEN
     `(\u:real^1. (g:real^2->real^N)(vector[drop t; drop u])) =
      (\u. if u IN interval[lift(--bb),lift bb]
           then g(vector[drop t; drop u]) else vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^1` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[drop t; drop u]:real^2`) THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \y:real^2. if y IN interval[vector[drop a; --bb],vector[drop b; bb]]
                   then (g:real^2->real^N) y else vec 0` THEN
  SUBGOAL_THEN `(G:real^2->real^N) absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    MATCH_MP REAL2_FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP INTEGRABLE_ON_SUBINTERVAL
    (CONJ th (ISPEC `interval[a:real^1,b]` SUBSET_UNIV)))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] INTEGRABLE_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^1` THEN
  EXPAND_TAC "G" THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[drop t; drop u]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC);;

let SPLIT_UNSHEARED_SLICES_INTEGRABLE = prove
 (`!a1 a2 (f:real^2^2->real^N).
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     continuous_map
       (general_linear_topology real_ring euclideanreal,euclidean) f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {g | ~(f g = vec 0)})
     ==> (!th:real^1. (\u:real^1. (f:real^2^2->real^N)
          (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th))) (cos(drop
              th)) **
           ring_mat2 a1 (drop u) (&0) a2 **
           ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
               th)))) integrable_on (:real^1)) /\
         (\th:real^1. integral (:real^1) (\u:real^1. (f:real^2^2->real^N)
          (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th))) (cos(drop
              th)) **
           ring_mat2 a1 (drop u) (&0) a2 **
           ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th)) (cos(drop
               th)))))
         integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT GEN_TAC THEN ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`;
    `general_linear_topology real_ring euclideanreal closure_of
       {g:real^2^2 | ~((f:real^2^2->real^N) g = vec 0)}`]
    SPLIT_CONJ_SUPPORT_BOUNDED_REAL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `uu:real`) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->real^N`]
    SPLIT_CONJ_CONTINUOUS_REAL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(\y:real^2. (f:real^2^2->real^N)
          (ring_mat2 (cos((y:real^2)$1)) (sin((y:real^2)$1))
              (--(sin((y:real^2)$1))) (cos((y:real^2)$1)) **
           ring_mat2 a1 (y$2) (&0) a2 **
           ring_mat2 (cos((y:real^2)$1)) (--(sin((y:real^2)$1)))
               (sin((y:real^2)$1)) (cos((y:real^2)$1))))`; `abs(a1 - a2) * uu`;
               `lift(&0)`; `lift(&2 * pi)`]
    CONTINUOUS_BAND_SLICES_INTEGRABLE) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y:real^2. (f:real^2^2->real^N)
          (ring_mat2 (cos((y:real^2)$1)) (sin((y:real^2)$1))
              (--(sin((y:real^2)$1))) (cos((y:real^2)$1)) **
           ring_mat2 a1 (y$2) (&0) a2 **
           ring_mat2 (cos((y:real^2)$1)) (--(sin((y:real^2)$1)))
               (sin((y:real^2)$1)) (cos((y:real^2)$1)))) =
      (\y:real^2. (f:real^2^2->real^N)
          (ring_mat2 (cos((y:real^2)$1)) (sin((y:real^2)$1))
              (--(sin((y:real^2)$1))) (cos((y:real^2)$1)) **
           ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
           ring_mat2 (cos((y:real^2)$1)) (--(sin((y:real^2)$1)))
               (sin((y:real^2)$1)) (cos((y:real^2)$1)))) o (\y:real^2.
               vector[y$1; inv(a1 - a2) * y$2]:real^2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2] THEN GEN_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_SUB_0; REAL_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
      SIMP_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_CMUL; CONTINUOUS_ON_CMUL;
               CONTINUOUS_ON_LIFT_COMPONENT; ARITH];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a1 - a2) * inv(a1 - a2) * (y:real^2)$2 = y$2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_SUB_0; REAL_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(y:real^2)$1`; `inv(a1 - a2) * (y:real^2)$2`])
      THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `(y:real^2)$1`;
      `inv(a1 - a2) * (y:real^2)$2`] SPLIT_CONJ_INVERTIBLE_REAL2) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs(a1 - a2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < abs x <=> ~(x = &0)`; REAL_SUB_0];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

let IWASAWA_UNIQUE_REAL2 = prove
 (`!b1 b2 x a b c1 c2 y a' b'.
     &0 < b1 /\ &0 < b2 /\ &0 < c1 /\ &0 < c2 /\
     a pow 2 + b pow 2 = &1 /\ a' pow 2 + b' pow 2 = &1 /\
     ring_mat2 b1 (b1 * x) (&0) b2 ** ring_mat2 a b (--b) a =
     ring_mat2 c1 (c1 * y) (&0) c2 ** ring_mat2 a' b' (--b') a'
     ==> b1 = c1 /\ b2 = c2 /\ x = y /\ a = a' /\ b = b'`,
  let eqs = REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
  SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
           VECTOR_2; ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `b2:real = c2` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `(b2 - c2) * (b2 + c2) = &0` MP_TAC THENL
     [eqs THEN CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a:real = a' /\ b:real = b'` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `~(c2 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    eqs THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `b1:real = c1` SUBST_ALL_TAC THENL
   [eqs THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(c1 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  eqs THEN CONV_TAC REAL_FIELD);;

let SPLIT_IWASAWA_SIGN_REAL2 = prove
 (`!p1 p2 u t b1 b2 x a b.
     &0 < b1 /\ &0 < b2 /\ a pow 2 + b pow 2 = &1 /\
     ring_mat2 p1 (p1 * u) (&0) p2 **
     ring_mat2 (cos t) (--(sin t)) (sin t) (cos t) =
     ring_mat2 b1 (b1 * x) (&0) b2 ** ring_mat2 a b (--b) a
     ==> ((p1 = b1 /\ p2 = b2) \/ (p1 = --b1 /\ p2 = --b2)) /\ u = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p1 * p2 = b1 * b2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `det:real^2^2->real`) THEN
    REWRITE_TAC[DET_MUL; RING_MAT2_REAL_VECTOR; DET_2; VECTOR_2] THEN
    SUBGOAL_THEN `cos t * cos t - --sin t * sin t = &1 /\
                  a * a - b * --b = &1`
     (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_SUB_RZERO;
                            REAL_MUL_RID]) THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    UNDISCH_TAC `a pow 2 + b pow 2 = &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p1 * p2` MP_TAC THENL
   [ASM_MESON_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_POS_LT] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`p1:real`; `p2:real`; `u:real`; `cos t`; `--(sin t)`;
      `b1:real`; `b2:real`; `x:real`; `a:real`; `b:real`]
      IWASAWA_UNIQUE_REAL2) THEN
    ASM_REWRITE_TAC[REAL_NEG_NEG] THEN ANTS_TAC THENL
     [MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`--p1:real`; `--p2:real`; `u:real`; `--(cos t)`; `sin t`;
      `b1:real`; `b2:real`; `x:real`; `a:real`; `b:real`]
      IWASAWA_UNIQUE_REAL2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_NEG_GT0] THEN CONJ_TAC THENL
       [MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_mat2 p1 (p1 * u) (&0) p2 **
                  ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
      SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
               SUM_2; VECTOR_2; ARITH] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let SPLIT_CHART_IN_BOX_REAL2 = prove
 (`!p1 p2 u t.
     ~(p1 * p2 = &0)
     ==> (ring_mat2 p1 (p1 * u) (&0) p2 **
          ring_mat2 (cos t) (--(sin t)) (sin t) (cos t) IN
          {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} <=>
          ((p1 IN real_interval[&1,exp(&1)] /\
            p2 IN real_interval[&1,exp(&1)]) \/
           (--p1 IN real_interval[&1,exp(&1)] /\
            --p2 IN real_interval[&1,exp(&1)])) /\
          u IN real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `x:real`; `k:real^2^2`] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `a:real`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    MP_TAC(SPECL [`p1:real`; `p2:real`; `u:real`; `t:real`; `b1:real`;
      `b2:real`; `x:real`; `a:real`; `b:real`] SPLIT_IWASAWA_SIGN_REAL2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_NEG_NEG; IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p1:real`; `p2:real`; `u:real`;
        `ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)`] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`--(sin t)`; `cos t`] THEN
      REWRITE_TAC[REAL_NEG_NEG] THEN
      MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN REAL_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`--p1:real`; `--p2:real`; `u:real`;
        `ring_mat2 (--(cos t)) (sin t) (--(sin t)) (--(cos t))`] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`sin t`; `--(cos t)`] THEN
        REWRITE_TAC[] THEN MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
        SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
                 SUM_2; VECTOR_2; ARITH] THEN REAL_ARITH_TAC]]]);;

let REAL4_HAS_INTEGRAL_PRODUCT = prove
 (`!(g:real^2->real) (h:real^2->real^P).
     (\x. lift(g x)) absolutely_integrable_on (:real^2) /\
     h absolutely_integrable_on (:real^2)
     ==> ((\p:real^4. g(vector[p$1; p$2]) % h(vector[p$3; p$4])) has_integral
          (drop(integral (:real^2) (\x. lift(g x))) % integral (:real^2) h))
         (:real^4)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^2. vector[x$1; x$2] = x` ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p:real^4. (g:real^2->real)(vector[p$1; p$2]) %
                (h:real^2->real^P)(vector[p$3; p$4])`;
    `(:real^(2,2)finite_sum)`;
    `drop(integral (:real^2) (\x. lift((g:real^2->real) x))) %
     integral (:real^2) (h:real^2->real^P)`;
    `I:num->num`] HAS_INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM_2_2; PERMUTES_I; REAL4_TWIZZLE_IMAGE_UNIV]
      THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\u:real^1 v:real^P. drop u % v`;
    `\x:real^2. lift((g:real^2->real) x)`; `h:real^2->real^P`;
    `(:real^2)`; `(:real^2)`] HAS_DOUBLE_INTEGRAL_PCROSS) THEN
  ASM_REWRITE_TAC[UNIV_PCROSS_UNIV; LIFT_DROP] THEN ANTS_TAC THENL
   [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
    REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PASTECART; FSTCART_PASTECART;
              SNDCART_PASTECART; REAL4_TWIZZLE_PASTECART; VECTOR_4] THEN
  ASM_REWRITE_TAC[]);;

let REAL2_HAS_INTEGRAL_PRODUCT =
  let pc = prove
   (`!(x:real^1) (y:real^1).
       (lambda i. (pastecart x y)$I i):real^2 = vector[drop x; drop y]`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; VECTOR_2; ARITH;
             I_THM; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; drop] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let dimeq = prove
   (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
    ARITH_TAC) in
  let im = prove
   (`IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$I i):real^2) UNIV = UNIV`,
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
    X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `(lambda i. (y:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; ARITH]) in
  prove
 (`!(g:real^1->real) (h:real^1->real^P).
     (\x. lift(g x)) absolutely_integrable_on (:real^1) /\
     h absolutely_integrable_on (:real^1)
     ==> ((\p:real^2. g(lift(p$1)) % h(lift(p$2))) has_integral
          (drop(integral (:real^1) (\x. lift(g x))) % integral (:real^1) h))
         (:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:real^2. (g:real^1->real)(lift(p$1)) % (h:real^1->real^P)(lift(p$2))`;
    `(:real^(1,1)finite_sum)`;
    `drop(integral (:real^1) (\x. lift((g:real^1->real) x))) %
     integral (:real^1) (h:real^1->real^P)`;
    `I:num->num`] HAS_INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[dimeq; PERMUTES_I; im] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\u:real^1 v:real^P. drop u % v`;
    `\x:real^1. lift((g:real^1->real) x)`; `h:real^1->real^P`;
    `(:real^1)`; `(:real^1)`] HAS_DOUBLE_INTEGRAL_PCROSS) THEN
  ASM_REWRITE_TAC[UNIV_PCROSS_UNIV; LIFT_DROP] THEN ANTS_TAC THENL
   [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
    REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PASTECART; FSTCART_PASTECART;
              SNDCART_PASTECART; pc; VECTOR_2; LIFT_DROP]);;

let HAS_INTEGRAL_INV_1_EXP_1_UNIV = prove
 (`((\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0)) has_integral lift(&1))
   (:real^1) /\
   ((\t:real^1. lift(if &1 <= --drop t /\ --drop t <= exp(&1)
                     then inv(--drop t) else &0)) has_integral lift(&1))
   (:real^1)`,
  SUBGOAL_THEN
   `((\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                      then inv(drop t) else &0)) has_integral lift(&1))
    (:real^1)`
  ASSUME_TAC THENL
   [MP_TAC HAS_REAL_INTEGRAL_INV_1_EXP_1 THEN
    REWRITE_TAC[HAS_REAL_INTEGRAL; IMAGE_LIFT_REAL_INTERVAL] THEN
    ONCE_REWRITE_TAC[GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; LIFT_DROP; o_THM; IN_UNIV] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM DROP_NEG] THEN
  SUBGOAL_THEN `IMAGE (--) (:real^1) = (:real^1)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[VECTOR_NEG_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0)`;
    `lift(&1)`; `(:real^1)`] HAS_INTEGRAL_REFLECT_GEN) THEN
  ASM_REWRITE_TAC[]);;

let INV_BOX_PAIR_HAS_INTEGRAL_REAL2 = prove
 (`((\x:real^2. lift(
      (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
      (if &1 <= x$2 /\ x$2 <= exp(&1) then inv(x$2) else &0) +
      (if &1 <= --(x$1) /\ --(x$1) <= exp(&1) then inv(--(x$1)) else &0) *
      (if &1 <= --(x$2) /\ --(x$2) <= exp(&1) then inv(--(x$2)) else &0)))
     has_integral lift(&2)) (:real^2)`,
  STRIP_ASSUME_TAC HAS_INTEGRAL_INV_1_EXP_1_UNIV THEN
  SUBGOAL_THEN
   `(\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0))
    absolutely_integrable_on (:real^1) /\
    (\t:real^1. lift(if &1 <= --drop t /\ --drop t <= exp(&1)
                     then inv(--drop t) else &0))
    absolutely_integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[integrable_on]]) THEN
    REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. if &1 <= drop t /\ drop t <= exp(&1)
                then inv(drop t) else &0`;
    `\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0)`]
    REAL2_HAS_INTEGRAL_PRODUCT) THEN
  MP_TAC(ISPECL
   [`\t:real^1. if &1 <= --drop t /\ --drop t <= exp(&1)
                then inv(--drop t) else &0`;
    `\t:real^1. lift(if &1 <= --drop t /\ --drop t <= exp(&1)
                     then inv(--drop t) else &0)`]
    REAL2_HAS_INTEGRAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE
                (CONJUNCT1 HAS_INTEGRAL_INV_1_EXP_1_UNIV);
              MATCH_MP INTEGRAL_UNIQUE
                (CONJUNCT2 HAS_INTEGRAL_INV_1_EXP_1_UNIV)] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP HAS_INTEGRAL_ADD (CONJ th2 th1)))) THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; REAL_ARITH `&1 + &1 = &2`] THEN
  DISCH_THEN ACCEPT_TAC);;

let STRIP_BOX_HAS_INTEGRAL_REAL2 = prove
 (`((\y:real^2. if (&0 < y$1 /\ y$1 < pi) /\ (&0 <= y$2 /\ y$2 <= &1)
                then lift(&1) else vec 0) has_integral lift pi) (:real^2)`,
  SUBGOAL_THEN
   `!a b. a <= b
          ==> ((\t:real^1. lift(if a < drop t /\ drop t < b then &1 else &0))
               has_integral lift(b - a)) (:real^1) /\
              ((\t:real^1. lift(if a <= drop t /\ drop t <= b then &1 else &0))
               has_integral lift(b - a)) (:real^1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`lift a`; `lift b`; `lift(&1)`] HAS_INTEGRAL_CONST) THEN
    ASM_SIMP_TAC[CONTENT_1; LIFT_DROP; GSYM LIFT_CMUL;
                 REAL_MUL_RID] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM HAS_INTEGRAL_OPEN_INTERVAL]);
      FIRST_ASSUM MP_TAC] THEN
    ONCE_REWRITE_TAC[GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; LIFT_DROP; IN_UNIV] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= pi /\ &0 <= &1` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
    (ASSUME `&0 <= pi`))) THEN MP_TAC(CONJUNCT2(MATCH_MP th
    (ASSUME `&0 <= &1`)))) THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. if &0 < drop t /\ drop t < pi then &1 else &0`;
    `\t:real^1. lift(if &0 <= drop t /\ drop t <= &1 then &1 else &0)`]
    REAL2_HAS_INTEGRAL_PRODUCT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[integrable_on]]) THEN
    REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN COND_CASES_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE)) THEN
  REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; REAL_MUL_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LIFT_DROP] THEN GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[LIFT_NUM; REAL_MUL_LZERO;
    REAL_MUL_RZERO; REAL_MUL_LID] THEN ASM_MESON_TAC[]);;

let SPLIT_BOX_CHART_HAS_INTEGRAL_REAL4 = prove
 (`((\p:real^4. ((if &1 <= p$1 /\ p$1 <= exp(&1) then inv(p$1) else &0) *
       (if &1 <= p$2 /\ p$2 <= exp(&1) then inv(p$2) else &0) +
       (if &1 <= --(p$1) /\ --(p$1) <= exp(&1) then inv(--(p$1)) else &0) *
       (if &1 <= --(p$2) /\ --(p$2) <= exp(&1) then inv(--(p$2)) else &0)) %
      (if (&0 < p$3 /\ p$3 < pi) /\ (&0 <= p$4 /\ p$4 <= &1)
        then lift(&1) else vec 0)) has_integral lift(&2 * pi)) (:real^4)`,
  SUBGOAL_THEN `!t. &0 <= (if &1 <= t /\ t <= exp(&1) then inv(t) else &0)`
      ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_REFL]
    THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^2. ((if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1)
      else &0) *
       (if &1 <= x$2 /\ x$2 <= exp(&1) then inv(x$2) else &0) +
       (if &1 <= --(x$1) /\ --(x$1) <= exp(&1) then inv(--(x$1)) else &0) *
       (if &1 <= --(x$2) /\ --(x$2) <= exp(&1) then inv(--(x$2)) else &0))`;
           `\y:real^2. (if (&0 < y$1 /\ y$1 < pi) /\ (&0 <= y$2 /\ y$2 <= &1)
        then lift(&1) else vec 0)`]
    REAL4_HAS_INTEGRAL_PRODUCT) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    (CONJ_TAC THENL
      [ALL_TAC;
       SMT_TAC[integrable_on; INV_BOX_PAIR_HAS_INTEGRAL_REAL2;
                 STRIP_BOX_HAS_INTEGRAL_REAL2]]) THEN
    REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE INV_BOX_PAIR_HAS_INTEGRAL_REAL2;
              MATCH_MP INTEGRAL_UNIQUE STRIP_BOX_HAS_INTEGRAL_REAL2;
              LIFT_DROP; GSYM LIFT_CMUL]);;

let INV_BOX_PAIR_WEIGHT_REAL2 = prove
 (`!x1 x2. ((if &1 <= x1 /\ x1 <= exp(&1) then inv(x1) else &0) *
       (if &1 <= x2 /\ x2 <= exp(&1) then inv(x2) else &0) +
       (if &1 <= --(x1) /\ --(x1) <= exp(&1) then inv(--(x1)) else &0) *
       (if &1 <= --(x2) /\ --(x2) <= exp(&1) then inv(--(x2)) else &0)) =
      if ((&1 <= x1 /\ x1 <= exp(&1)) /\ (&1 <= x2 /\ x2 <= exp(&1)) \/
        (&1 <= --x1 /\ --x1 <= exp(&1)) /\ (&1 <= --x2 /\ --x2 <= exp(&1)))
      then inv(abs(x1 * x2)) else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_INV_MUL] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`;
               REAL_ARITH `&1 <= --x ==> abs x = --x`; REAL_INV_NEG] THEN
  TRY(POP_ASSUM MP_TAC) THEN TRY(POP_ASSUM MP_TAC) THEN
  TRY(POP_ASSUM MP_TAC) THEN TRY(POP_ASSUM MP_TAC) THEN
  TRY(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC);;

let SPLIT_BOX_CHART_INTEGRAND_REAL4 = prove
 (`!p:real^4.
     (if p IN {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}
      then inv(abs(p$1 * p$2)) %
           (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN
            {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}
            then lift(&1) else vec 0)
      else vec 0) =
     ((if &1 <= p$1 /\ p$1 <= exp(&1) then inv(p$1) else &0) *
       (if &1 <= p$2 /\ p$2 <= exp(&1) then inv(p$2) else &0) +
       (if &1 <= --(p$1) /\ --(p$1) <= exp(&1) then inv(--(p$1)) else &0) *
       (if &1 <= --(p$2) /\ --(p$2) <= exp(&1) then inv(--(p$2)) else &0)) %
     (if (&0 < p$3 /\ p$3 < pi) /\ (&0 <= p$4 /\ p$4 <= &1)
        then lift(&1) else vec 0)`,
  GEN_TAC THEN REWRITE_TAC[KS_CHART_MATRIX_REAL4; INV_BOX_PAIR_WEIGHT_REAL2]
      THEN
  COND_CASES_TAC THENL
   [POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[SPLIT_CHART_IN_BOX_REAL2; IN_REAL_INTERVAL] THEN
    ASM_CASES_TAC `&0 <= (p:real^4)$4 /\ p$4 <= &1` THEN
    ASM_CASES_TAC
     `(&1 <= (p:real^4)$1 /\ p$1 <= exp(&1)) /\
      (&1 <= p$2 /\ p$2 <= exp(&1)) \/
      (&1 <= --(p$1) /\ --(p$1) <= exp(&1)) /\
      (&1 <= --(p$2) /\ --(p$2) <= exp(&1))` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[IN_ELIM_THM; DE_MORGAN_THM]) THEN
  STRIP_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO] THEN
    MATCH_MP_TAC(TAUT `F ==> q`) THEN
    UNDISCH_TAC `(p:real^4)$1 * p$2 = &0` THEN REWRITE_TAC[REAL_ENTIRE] THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO];
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO]]);;

let SPLIT_BOX_CHART_INTEGRAL_REAL4 = prove
 (`(\p:real^4. inv(abs(p$1 * p$2)) %
           (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN
            {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}
            then lift(&1) else vec 0)) absolutely_integrable_on {p:real^4 |
                ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} /\
   integral {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} (\p:real^4.
       inv(abs(p$1 * p$2)) %
           (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN
            {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}
            then lift(&1) else vec 0)) = lift(&2 * pi)`,
  SUBGOAL_THEN `((\p:real^4. inv(abs(p$1 * p$2)) %
           (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN
            {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}
            then lift(&1) else vec 0)) has_integral lift(&2 * pi)) {p:real^4 |
                ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
    REWRITE_TAC[SPLIT_BOX_CHART_INTEGRAND_REAL4;
                SPLIT_BOX_CHART_HAS_INTEGRAL_REAL4];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE th]) THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[integrable_on]] THEN
  REWRITE_TAC[DIMINDEX_1] THEN REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[GSYM drop; DROP_CMUL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_ABS_POS] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_POS]);;

let SPLIT_BOX_IMAGE_CHART_REAL2 = prove
 (`{g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} =
   IMAGE (\p:real^4. (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))
         (interval[vector[&1; &1; &0; &0], vector[exp(&1); exp(&1); &2 * pi;
             &1]])`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; KS_CHART_MATRIX_REAL4] THEN
  X_GEN_TAC `g:real^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_REAL_INTERVAL] THEN
    MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `x:real`; `k:real^2^2`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `a:real`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`a:real`; `--b:real`] SINCOS_TOTAL_2PI) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `a pow 2 + b pow 2 = &1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b = --(sin t)` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `vector[b1; b2; t; x]:real^4` THEN
    REWRITE_TAC[VECTOR_4; IN_INTERVAL; DIMINDEX_4; FORALL_4] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_NEG_NEG]; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `p:real^4` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(p:real^4)$1`; `(p:real^4)$2`; `(p:real^4)$4`;
      `ring_mat2 (cos((p:real^4)$3)) (--(sin(p$3))) (sin(p$3)) (cos(p$3))`] THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MAP_EVERY EXISTS_TAC [`--(sin((p:real^4)$3))`; `cos((p:real^4)$3)`] THEN
    REWRITE_TAC[REAL_NEG_NEG] THEN MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN
    REAL_ARITH_TAC]);;

let SPLIT_BOX_COMPACT_IN_GL2 = prove
 (`compact_in (general_linear_topology real_ring euclideanreal)
   {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}`,
  REWRITE_TAC[SPLIT_BOX_IMAGE_CHART_REAL2] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `subtopology euclidean (interval[vector[&1; &1; &0; &0],
      vector[exp(&1); exp(&1); &2 * pi; &1]]:real^4->bool)` THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN;
                COMPACT_INTERVAL];
    MATCH_MP_TAC SPLIT_CHART_CONTINUOUS_MAP_GL2 THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4;
                IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^4` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC]);;

let SPLIT_BOX_HAAR_FINITE_BOREL = prove
 (`!mu. haar_measure (general_linear_group real_ring) (general_linear_topology
     real_ring euclideanreal) mu
        ==> {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} IN measure_finite mu /\
            borel_in (general_linear_topology real_ring euclideanreal)
            {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}`,
  GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SPLIT_BOX_COMPACT_IN_GL2] THEN
  MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
  ASM_REWRITE_TAC[SPLIT_BOX_COMPACT_IN_GL2]);;

let BOREL_MEASURABLE_MAP_COND_CONST =
  let cin = prove
   (`!p (a:real^N) b u.
       (if p then a else b) IN u <=> p /\ a IN u \/ ~p /\ b IN u`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  prove
 (`!top (s:A->bool) (a:real^N) b.
     borel_in top s
     ==> borel_measurable_map (top,euclidean) (\x. if x IN s then a else b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[borel_measurable_map; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN REWRITE_TAC[cin] THEN
  MAP_EVERY ASM_CASES_TAC [`(a:real^N) IN u`; `(b:real^N) IN u`] THEN
  ASM_REWRITE_TAC[TAUT `p \/ ~p <=> T`] THEN
  REWRITE_TAC[SET_RULE `{x:A | x IN t /\ x IN s} = t INTER s`;
              SET_RULE `{x:A | x IN t /\ ~(x IN s)} = t DIFF s`;
              SET_RULE `{x:A | x IN t} = t`; EMPTY_GSPEC] THEN
  ASM_SIMP_TAC[BOREL_IN_INTER; BOREL_IN_DIFF; BOREL_IN_TOPSPACE;
               BOREL_IN_EMPTY]);;

let SPLIT_ORBITAL_INTEGRAL_CHART_VALUE_CG = prove
 (`!mu cg. haar_measure (general_linear_group real_ring:(real^2^2)group)
          (general_linear_topology real_ring euclideanreal) mu
        /\ (!fq:real^2^2->real^N.
             borel_measurable_map (general_linear_topology real_ring
                 euclideanreal,euclidean) fq
             ==> (measure_integrable mu fq <=>
                  measure_integrable (restrict_measure lebesgue_measure
                      {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
                   (\p. inv(abs(p$1 * p$2)) % fq (vector[vector[p$1 * cos(p$3)
                       + p$1 * p$4 * sin(p$3);
                      p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
               vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))) /\
                 measure_integral mu fq =
                 cg % measure_integral (restrict_measure lebesgue_measure
                     {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
                   (\p. inv(abs(p$1 * p$2)) % fq (vector[vector[p$1 * cos(p$3)
                       + p$1 * p$4 * sin(p$3);
                      p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
               vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)))
        ==> !a1 a2 (nu:(real^2^2)measure_space) c (f:real^2^2->real^N)
                  (w:real^2^2->real).
    (!h. borel_measurable_map
          (subtopology (general_linear_topology real_ring euclideanreal)
            (group_centralizer (general_linear_group real_ring)
              {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),euclidean)
          (lift o h)
         ==> (measure_real_integrable nu h <=>
              measure_real_integrable
                (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                     inv(abs(x$1 * x$2)))) /\
             measure_real_integral nu h =
             c * measure_real_integral
                  (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                  (\x. h (vector[vector[x$1; &0]; vector[&0; x$2]]) *
                       inv(abs(x$1 * x$2)))) /\
    ~(c = &0) /\
    section_fn_on (general_linear_group real_ring)
      (general_linear_topology real_ring euclideanreal)
      (vector[vector[a1; &0]; vector[&0; a2]]) nu f w /\
    ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
                   continuous_map (general_linear_topology real_ring
                       euclideanreal,euclidean) f /\
                   compact_in (general_linear_topology real_ring euclideanreal)
                       (general_linear_topology real_ring euclideanreal
                       closure_of {g | ~(f g = vec 0)}) /\
                   borel_measurable_map (general_linear_topology real_ring
                       euclideanreal,euclidean) (\g:real^2^2.
                       (w:real^2^2->real) g % (f:real^2^2->real^N)(matrix_inv g
                       ** (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) **
                       g))
                   ==> measure_integral mu (\g:real^2^2. (w:real^2^2->real) g %
                       (f:real^2^2->real^N)(matrix_inv g ** (vector[vector[a1;
                       &0]; vector[&0; a2]]:real^2^2) ** g)) =
                       (cg * inv c) % integral (:real^2) (\y:real^2. if &0 <
                           y$1 /\ y$1 < pi
                      then (f:real^2^2->real^N) (ring_mat2 (cos((y:real^2)$1))
                          (sin(y$1)) (--sin(y$1)) (cos(y$1)) **
         ring_mat2 a1 ((a1 - a2) * y$2) (&0) a2 **
         ring_mat2 (cos(y$1)) (--sin(y$1)) (sin(y$1)) (cos(y$1))) else vec 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ch")) THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
    `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`] THEN STRIP_TAC THEN
  REMOVE_THEN "ch" (MP_TAC o SPEC `(\g:real^2^2. (w:real^2^2->real) g %
      (f:real^2^2->real^N)(matrix_inv g ** (vector[vector[a1; &0]; vector[&0;
      a2]]:real^2^2) ** g))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
    `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`]
    SPLIT_CHART_SECTION_ABSOLUTELY_INTEGRABLE) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
    `c:real`; `f:real^2^2->real^N`; `w:real^2^2->real`]
    SPLIT_CHART_SECTION_INTEGRAL) THEN
  ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV]
      THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `lebesgue_measurable {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    SUBGOAL_THEN
     `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
      {p | ~(p$1 * p$2 = &0)} INTER {p | p$3 > &0} INTER {p | p$3 < pi}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  W(fun (asl,w) -> let mi = rand(lhand w) in
     MP_TAC(ISPECL [rand(rand(rator mi)); rand mi]
       MEASURE_INTEGRAL_RESTRICT_LEBESGUE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_ASSOC]);;

let INV_BOX_HAS_INTEGRAL_REAL2 = prove
 (`((\x:real^2. lift(
      (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
      (if &1 <= x$2 /\ x$2 <= exp(&1) then inv(x$2) else &0)))
     has_integral lift(&1)) (:real^2)`,
  SUBGOAL_THEN
   `(\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MESON_TAC[integrable_on; CONJUNCT1 HAS_INTEGRAL_INV_1_EXP_1_UNIV]] THEN
    REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. if &1 <= drop t /\ drop t <= exp(&1)
                then inv(drop t) else &0`;
    `\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0)`]
    REAL2_HAS_INTEGRAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE
                (CONJUNCT1 HAS_INTEGRAL_INV_1_EXP_1_UNIV)] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID] THEN
  REWRITE_TAC[GSYM LIFT_CMUL]);;

let TORUS_TBOX_IMAGE_DIAG_REAL2 = prove
 (`!a1 a2:real.
     ~(a1 * a2 = &0) /\ ~(a1 = a2)
     ==> {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]} =
         IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
               (interval[vector[&1; &1],vector[exp(&1); exp(&1)]])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CENTRALIZER_DIAG_GL2_REAL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; LEFT_AND_EXISTS_THM] THEN
  X_GEN_TAC `t:real^2^2` THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:real^2` THEN
  ASM_CASES_TAC `t = vector[vector[(x:real^2)$1; &0]; vector[&0;
      x$2]]:real^2^2` THEN
  ASM_REWRITE_TAC[VECTOR_2; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                  IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REAL_ARITH_TAC);;

let TORUS_TBOX_HAAR_FINITE_BOREL = prove
 (`!a1 a2 nu.
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     haar_measure
      (subgroup_generated (general_linear_group real_ring)
        (group_centralizer (general_linear_group real_ring)
          {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
      (subtopology (general_linear_topology real_ring euclideanreal)
        (group_centralizer (general_linear_group real_ring)
          {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2})) nu
     ==> {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]} IN measure_finite nu
                           /\
         borel_in (subtopology (general_linear_topology real_ring euclideanreal)
                    (group_centralizer (general_linear_group real_ring)
                      {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
          {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `compact_in (subtopology (general_linear_topology real_ring euclideanreal)
                    (group_centralizer (general_linear_group real_ring)
                      {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
          {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    ASM_SIMP_TAC[TORUS_TBOX_IMAGE_DIAG_REAL2] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean
      (interval[vector[&1; &1],vector[exp(&1); exp(&1)]]:real^2->bool)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN;
                  COMPACT_INTERVAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subtopology euclidean
      (interval[vector[&1; &1],vector[exp(&1); exp(&1)]]:real^2->bool)`;
      `\x:real^2. vector[x$1; &0; &0; x$2]:real^4`]
      CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
    REWRITE_TAC[VECTOR_4; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_INTERVAL; DIMINDEX_2;
                  FORALL_2; VECTOR_2] THEN
      GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x - &0 * &0 = &0)`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]);;

let TORUS_TBOX_CHART_INTEGRAL_REAL2 = prove
 (`!a1 a2:real.
     ~(a1 * a2 = &0) /\ ~(a1 = a2)
     ==> measure_real_integrable
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x. (if vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2 IN
                   {t:real^2^2 | t IN group_centralizer
                                   (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}
                then &1 else &0) * inv(abs(x$1 * x$2))) /\
         measure_real_integral
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x. (if vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2 IN
                   {t:real^2^2 | t IN group_centralizer
                                   (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}
                then &1 else &0) * inv(abs(x$1 * x$2))) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TORUS_TBOX_IMAGE_DIAG_REAL2) THEN
  SUBGOAL_THEN `{x:real^2 | ~(x$1 * x$2 = &0)} IN measure_sets lebesgue_measure`
  ASSUME_TAC THENL
   [REWRITE_TAC[LEBESGUE_MEASURE_SETS] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
  SUBGOAL_THEN
   `!x:real^2 y. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2 =
                 vector[vector[y$1; &0]; vector[&0; y$2]] <=> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE; UNWIND_THM1] THEN
  SUBGOAL_THEN
   `(\x:real^2. if x IN {x:real^2 | ~(x$1 * x$2 = &0)}
               then (if x IN interval[vector[&1; &1],vector[exp(&1); exp(&1)]]
                     then &1 else &0) * inv(abs(x$1 * x$2))
               else &0) =
    (\x. (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
         (if &1 <= x$2 /\ x$2 <= exp(&1) then inv(x$2) else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    X_GEN_TAC `x:real^2` THEN
    ASM_CASES_TAC `&1 <= (x:real^2)$1 /\ x$1 <= exp(&1)` THEN
    ASM_CASES_TAC `&1 <= (x:real^2)$2 /\ x$2 <= exp(&1)` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COND_ID] THEN
    SUBGOAL_THEN `&0 < (x:real^2)$1 /\ &0 < x$2` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL; REAL_ENTIRE; REAL_ABS_MUL;
                 REAL_INV_MUL; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\x:real^2. (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1)
                             else &0) *
         (if &1 <= x$2 /\ x$2 <= exp(&1) then inv(x$2) else &0)`
    LEBESGUE_REAL_INTEGRAL_POS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real^2` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC INV_BOX_HAS_INTEGRAL_REAL2 THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP INTEGRAL_UNIQUE th) THEN
    ASSUME_TAC(MATCH_MP HAS_INTEGRAL_INTEGRABLE th)) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let TORUS_REAL2_HAAR_TBOX_MEASURE = prove
 (`!a1 a2 nu c.
     ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
     haar_measure
      (subgroup_generated (general_linear_group real_ring) (group_centralizer
          (general_linear_group real_ring)
          {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
      (subtopology (general_linear_topology real_ring euclideanreal)
          (group_centralizer (general_linear_group real_ring)
          {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2})) nu /\
     (!h. borel_measurable_map
           (subtopology (general_linear_topology real_ring euclideanreal)
               (group_centralizer (general_linear_group real_ring)
          {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}),
            euclidean) (lift o h)
          ==> (measure_real_integrable nu h <=>
               measure_real_integrable (restrict_measure lebesgue_measure
                   {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h(vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2) *
                     inv(abs(x$1 * x$2)))) /\
              measure_real_integral nu h =
              c * measure_real_integral (restrict_measure lebesgue_measure
                  {x:real^2 | ~(x$1 * x$2 = &0)})
                (\x. h(vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2) *
                     inv(abs(x$1 * x$2))))
     ==> measure_value nu {t:real^2^2 | t IN group_centralizer
         (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]} = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`]
    TORUS_TBOX_HAAR_FINITE_BOREL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nu:(real^2^2)measure_space`; `{t:real^2^2 | t IN
      group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}`; `&1`]
    MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\t:real^2^2. if t IN {t:real^2^2 | t IN
      group_centralizer (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]} then &1 else &0`)
                           THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_DEF; COND_RAND; LIFT_NUM] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TORUS_TBOX_CHART_INTEGRAL_REAL2; REAL_MUL_LID; REAL_MUL_RID] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N = prove
 (`!mu cg.
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) mu /\
     (!fq:real^2^2->real^N.
          borel_measurable_map
            (general_linear_topology real_ring euclideanreal,euclidean) fq
          ==> (measure_integrable mu fq <=>
               measure_integrable (restrict_measure lebesgue_measure {p:real^4
                   | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
                (\p. inv(abs(p$1 * p$2)) % fq (vector[vector[p$1 * cos(p$3) +
                    p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2))) /\
              measure_integral mu fq =
              cg % measure_integral
                     (restrict_measure lebesgue_measure {p:real^4 | ~(p$1 * p$2
                         = &0) /\ &0 < p$3 /\ p$3 < pi})
                (\p. inv(abs(p$1 * p$2)) % fq (vector[vector[p$1 * cos(p$3) +
                    p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)))
     ==> measure_value mu {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} = &2 * pi * cg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `mu:(real^2^2)measure_space` SPLIT_BOX_HAAR_FINITE_BOREL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `{g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}`; `basis 1:real^N`]
    MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\g:real^2^2. if g IN {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} then basis 1:real^N else
                 vec 0`) THEN
  ASM_SIMP_TAC[BOREL_MEASURABLE_MAP_COND_CONST] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `lebesgue_measurable {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3
      /\ p$3 < pi}` ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    SUBGOAL_THEN
     `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
      {p | ~(p$1 * p$2 = &0)} INTER {p | p$3 > &0} INTER {p | p$3 < pi}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (\x:real^1. drop x % (basis 1:real^N))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:real^1. x`; `basis 1:real^N`] LINEAR_VMUL_DROP) THEN
    REWRITE_TAC[LINEAR_ID];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC SPLIT_BOX_CHART_INTEGRAL_REAL4 THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP ABSOLUTELY_INTEGRABLE_LINEAR
    (CONJ th (ASSUME `linear (\x:real^1. drop x % (basis 1:real^N))`)))) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP HAS_INTEGRAL_LINEAR
    (CONJ (MATCH_MP INTEGRABLE_INTEGRAL
            (MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE th))
          (ASSUME `linear (\x:real^1. drop x % (basis 1:real^N))`)))) THEN
  ASM_REWRITE_TAC[o_DEF; LIFT_DROP] THEN
  SUBGOAL_THEN
   `!p:real^4. drop(inv(abs(p$1 * p$2)) %
                 (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN {g:real^2^2 |
                ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} then lift(&1) else vec 0))
                 % (basis 1:real^N) =
              inv(abs(p$1 * p$2)) %
              (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN {g:real^2^2 |
                ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} then basis 1:real^N else
                 vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[DROP_CMUL; LIFT_DROP; DROP_VEC; REAL_MUL_RID; REAL_MUL_RZERO;
                VECTOR_MUL_LZERO; VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}`;
    `\p:real^4. inv(abs(p$1 * p$2)) %
              (if (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                   p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
            vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2) IN {g:real^2^2 |
                ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} then basis 1:real^N else
                 vec 0)`]
    MEASURE_INTEGRAL_RESTRICT_LEBESGUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; VECTOR_MUL_RCANCEL] THEN
  SIMP_TAC[BASIS_NONZERO; DIMINDEX_GE_1; LE_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC);;

let GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF = prove
 (`!(f:real^2^2->complex) mu.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
         f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       ((general_linear_topology real_ring euclideanreal) closure_of {g | ~(f g
           = vec 0)}) /\
     haar_measure (general_linear_group real_ring) (general_linear_topology
         real_ring euclideanreal) mu
     ==> !a1 a2 nu I.
           ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
           haar_measure (subgroup_generated (general_linear_group real_ring)
               (group_centralizer (general_linear_group real_ring)
               {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}))
             (subtopology (general_linear_topology real_ring euclideanreal)
                 (group_centralizer (general_linear_group real_ring)
                 {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2})) nu /\
           is_orbital_integral_on (general_linear_group real_ring)
               (general_linear_topology real_ring euclideanreal)
               (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) mu nu f I
           ==> I = Cx(measure_value mu {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k} /
                      measure_value nu {t:real^2^2 | t IN group_centralizer
                          (general_linear_group real_ring)
                              {vector[vector[a1; &0]; vector[&0; a2]]} /\
                       t$1$1 IN real_interval[&1,exp(&1)] /\
                       t$2$2 IN real_interval[&1,exp(&1)]}) *
                   split_transform f a1 a2 / Cx(&2 * abs(a1 - a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mu:(real^2^2)measure_space) =
                group_carrier (general_linear_group real_ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal)
       (mu:(real^2^2)measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(SPEC `mu:(real^2^2)measure_space`
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cg:real` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`]
    TORUS_REAL2_HAAR_REAL_INTEGRAL_COORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(SPECL [`mu:(real^2^2)measure_space`; `cg:real`]
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`; `c:real`]
    TORUS_REAL2_HAAR_TBOX_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_orbital_integral_on]) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real^2^2->real`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`;
    `\x:real^2^2. w x % f(group_mul (general_linear_group real_ring) (group_inv
        (general_linear_group real_ring) x)
                       (group_mul (general_linear_group real_ring)
                           (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)
                           x)):complex`;
    `\g:real^2^2. w g % f(matrix_inv g ** (vector[vector[a1; &0]; vector[&0;
        a2]]:real^2^2) ** g):complex`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `cg:real`]
    (INST_TYPE [`:2`,`:N`] SPLIT_ORBITAL_INTEGRAL_CHART_VALUE_CG)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`; `nu:(real^2^2)measure_space`;
    `c:real`; `f:real^2^2->complex`; `w:real^2^2->real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_VECTOR_MUL THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [section_fn_on]) THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONJ_CONTINUOUS_MAP_GL2_REAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->complex`]
    SPLIT_STRIP_INTEGRAL_ITERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `f:real^2^2->complex`]
    SPLIT_UNSHEARED_SLICES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `a1:real`; `a2:real`]
    SPLIT_TRANSFORM_HALF_TURN_SHEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; complex_div; GSYM CX_INV; COMPLEX_MUL_ASSOC;
              GSYM CX_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = b * c ==> a * s = (b * s) * c:complex`) THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
  SUBGOAL_THEN `~(c = &0) /\ ~(abs(a1 - a2) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(c = &0)` THEN UNDISCH_TAC `~(abs(a1 - a2) = &0)` THEN
  CONV_TAC REAL_FIELD);;

the_interface := archorbsplit_saved_interface;;
