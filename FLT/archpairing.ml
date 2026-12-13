(* ========================================================================= *)
(* Archimedean discrete-series pairing for GL2(R): for a smooth compactly    *)
(* supported f of SO(2) bi-weight m the discrete-series pairing of its split *)
(* and elliptic orbital transforms vanishes at every j with m + 2 <= j or j  *)
(* + m odd, and for 2 <= j <= m + 1 the elliptic integral against the        *)
(* Chebyshev U_(j-2)(cos th) is a fixed multiple of the split integral       *)
(* against sinh((j - 1) |t|).                                                *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   DISCRETE_SERIES_PAIRING_ENTRY_SLICE_EQ_ZERO_OF_WEIGHT                   *)
(*   EXISTS_ELLIPTIC_INTEGRAL_CHEBYSHEV_U_EQ_OF_LE_WEIGHT                    *)
(*                                                                           *)
(* Conventions: the first theorem is stated per slice (every j and r). The   *)
(* Chebyshev U_(j-2)(cos th) is written sin((j - 1) th) / sin th (equal on   *)
(* (0,pi), as in discrete_series_pairing), sinh x as (exp x - exp(--x)) / 2, *)
(* the constant is kappa = 2 pi, and the integrals over [0,pi] are integrals *)
(* over interval[lift(&0),lift pi]. The second theorem assumes               *)
(* smooth_compact_gl2r f. The PAIR_ theorems are helpers.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 33 theorems of this file are kept.  *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/moebiusint.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/archgl2.ml";;

let PAIR_HALFLINE_ABSOLUTELY_INTEGRABLE = prove
 (`!(G:real->complex) (a:real) (C:real).
     (\c. G(drop c)) continuous_on {c:real^1 | a <= drop c} /\
     (!c:real. C <= c ==> G c = Cx(&0))
     ==> (\c:real^1. G(drop c)) absolutely_integrable_on {c:real^1 | a < drop
         c}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `(D:real) = max C a + &1` THEN
  MP_TAC(BETA_RULE(ISPECL [`\c:real^1. (G:real->complex)(drop c)`;
    `{c:real^1 | a < drop c}`] ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\x:real^1. if x IN {c:real^1 | a < drop c}
                then (G:real->complex)(drop x) else vec 0) =
    (\x. if x IN interval(lift a,lift D) then G(drop x) else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `c:real^1` THEN ASM_CASES_TAC `a < drop c` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0]
        THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "D" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\c:real^1. (G:real->complex)(drop c)`;
    `interval(lift a,lift D)`] ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV)] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC `interval[lift a,lift D]` THEN
  REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED; LEBESGUE_MEASURABLE_INTERVAL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{c:real^1 | a <= drop c}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

let PAIR_QUADRATIC_SUBSTITUTION = prove
 (`!(H:real->complex) (A:real) (B:real) (x0:real) (X:real).
     &0 < B /\ &0 <= x0 /\
     (\v. H(drop v)) continuous_on {v:real^1 | A + B * x0 pow 2 <= drop v} /\
     (!x:real. X <= x ==> H(A + B * x pow 2) = Cx(&0))
     ==> (\v:real^1. Cx(inv(&2 * sqrt(B * (drop v - A)))) * H(drop v))
           absolutely_integrable_on {v:real^1 | A + B * x0 pow 2 < drop v} /\
         integral {v:real^1 | A + B * x0 pow 2 < drop v}
           (\v. Cx(inv(&2 * sqrt(B * (drop v - A)))) * H(drop v)) =
         integral {x:real^1 | x0 < drop x} (\x. H(A + B * drop x pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (B:real) * x0 pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1. ((\x. lift(A + B * drop x pow 2)) has_vector_derivative
                lift(&2 * B * drop x)) (at x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(REAL_DIFF_CONV
     `((\t. A + B * t pow 2) has_real_derivative f) (atreal (drop x))`) THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1. x0 < drop x
      ==> abs(&2 * B * drop x) %
          (Cx(inv(&2 * sqrt(B * ((A + B * drop x pow 2) - A)))) *
           (H:real->complex)(A + B * drop x pow 2)) =
          H(A + B * drop x pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < B * drop x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(B * ((A + B * drop x pow 2) - A)) = B * drop x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_UNIQUE THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    SUBGOAL_THEN `abs(&2 * B * drop x) * inv(&2 * B * drop x) = &1`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (y:real) ==> abs(&2 * y) = &2 * y`;
        REAL_MUL_RINV;
                 REAL_ARITH `&0 < (y:real) ==> ~(&2 * y = &0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. (H:real->complex)(A + B * drop x pow 2))
    absolutely_integrable_on {x:real^1 | x0 < drop x}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. (H:real->complex)(A + B * t pow 2)`;
                   `x0:real`; `X:real`] PAIR_HALFLINE_ABSOLUTELY_INTEGRABLE)
                       THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\c:real^1. (H:real->complex)(A + B * drop c pow 2)) =
      (\v. H(drop v)) o (\c. lift(A + B * drop c pow 2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
      REWRITE_TAC[differentiable_on] THEN X_GEN_TAC `c:real^1` THEN
      DISCH_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN THEN
      REWRITE_TAC[differentiable] THEN
      EXISTS_TAC `\h:real^1. drop h % lift(&2 * B * drop c)` THEN
      REWRITE_TAC[GSYM has_vector_derivative] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{v:real^1 | A + B * x0 pow 2 <= drop v}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
      X_GEN_TAC `c:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(B:real) * a <= B * b ==> (A:real) + B * a <= A +
          B * b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v:real^1. Cx(inv(&2 * sqrt(B * (drop v - A)))) * (H:real->complex)(drop
       v)`;
    `\x:real^1. lift(A + B * drop x pow 2)`; `\x:real. &2 * B * x`;
    `{x:real^1 | x0 < drop x}`;
    `integral {x:real^1 | x0 < drop x}
       (\x. (H:real->complex)(A + B * drop x pow 2))`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[IN_ELIM_THM; LIFT_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ] THEN MATCH_MP_TAC REAL_POW_EQ THEN
      EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN
      REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_EQ_LCANCEL_IMP THEN EXISTS_TAC `B:real` THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV)
          THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^1. lift(A + B * drop x pow 2)) {x:real^1 | x0 < drop x} =
    {v:real^1 | A + B * x0 pow 2 < drop v}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `v:real^1` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN
      MATCH_MP_TAC(REAL_ARITH `(B:real) * a < B * b ==> (A:real) + B * a < A + B
          * b`) THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[ARITH_EQ];
      DISCH_TAC THEN EXISTS_TAC `lift(sqrt((drop v - A) / B))` THEN
      REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `&0 <= (drop v - A) / B` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[SQRT_POW_2] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN
        UNDISCH_TAC `&0 < (B:real)` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LT_RSQRT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\x:real^1. (H:real->complex)(A + B * drop x pow 2)` THEN
      ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP];
      MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP]];
    REWRITE_TAC[]]);;

let PAIR_RING_MAT2_MUL_REAL = prove
 (`!a b c d e f g h:real.
     (ring_mat2 a b c d ** ring_mat2 e f g h:real^2^2) =
     ring_mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h)`,
  SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
           RING_MAT2_COMPONENT; ARITH]);;

let PAIR_WEIGHT_DIAGONAL_FORMULA =
  let PAIR_ROTATION_DIAGONAL_PRODUCT = prove
   (`!s t l1 l2:real.
       ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
       ring_mat2 l1 (&0) (&0) l2 **
       ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2 =
       ring_mat2 ((l1 + l2) / &2 * cos(s + t) + (l1 - l2) / &2 * cos(s - t))
                 ((l1 + l2) / &2 * sin(s + t) - (l1 - l2) / &2 * sin(s - t))
                 (--((l1 + l2) / &2 * sin(s + t)) - (l1 - l2) / &2 * sin(s - t))
                 ((l1 + l2) / &2 * cos(s + t) - (l1 - l2) / &2 * cos(s - t))`,
    REWRITE_TAC[PAIR_RING_MAT2_MUL_REAL; RING_MAT2_EQ; COS_ADD; SIN_ADD;
                COS_SUB; SIN_SUB] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING) in
  prove
   (`!(m:num) (f:real^2^2->complex) (a:real) (b:real) (c:real) (d:real).
       so2_bi_weight m f /\ ~(complex((a + d) / &2,(b - c) / &2) = Cx(&0))
       ==> f(ring_mat2 a b c d) =
           (complex((a + d) / &2,(b - c) / &2) /
            Cx(norm(complex((a + d) / &2,(b - c) / &2)))) pow m *
           f(ring_mat2 (norm(complex((a + d) / &2,(b - c) / &2)) +
                        norm(complex((a - d) / &2,--((b + c) / &2))))
                       (&0) (&0)
                       (norm(complex((a + d) / &2,(b - c) / &2)) -
                        norm(complex((a - d) / &2,--((b + c) / &2)))))`,
    SUBGOAL_THEN `!z:complex. Re z = norm z * cos(Arg z) /\ Im z = norm z *
        sin(Arg z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `z:complex` ARG))) THEN
      ABBREV_TAC `r = norm(z:complex)` THEN ABBREV_TAC `t = Arg z` THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; RE_MUL_CX; IM_MUL_CX;
                  RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    ABBREV_TAC `al = complex((a + d) / &2,(b - c) / &2)` THEN
    ABBREV_TAC `be = complex((a - d) / &2,--((b + c) / &2))` THEN
    STRIP_TAC THEN
    ABBREV_TAC `p = Arg al` THEN ABBREV_TAC `q = Arg be` THEN
    SUBGOAL_THEN
     `(a + d) / &2 = norm(al:complex) * cos p /\ (b - c) / &2 = norm al * sin p
         /\
      (a - d) / &2 = norm(be:complex) * cos q /\ --((b + c) / &2) = norm be *
          sin q`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(SPEC `al:complex` th));
                                        GSYM(CONJUNCT2(SPEC `al:complex` th));
                                        GSYM(CONJUNCT1(SPEC `be:complex` th));
                                        GSYM(CONJUNCT2(SPEC `be:complex` th))])
                                            THEN
      MAP_EVERY EXPAND_TAC ["al"; "be"] THEN REWRITE_TAC[RE; IM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 a b c d =
      ring_mat2 (cos((p + q) / &2)) (sin((p + q) / &2))
                (--(sin((p + q) / &2))) (cos((p + q) / &2)) **
      ring_mat2 (norm(al:complex) + norm(be:complex)) (&0) (&0) (norm al - norm
          be) **
      ring_mat2 (cos((p - q) / &2)) (sin((p - q) / &2))
                (--(sin((p - q) / &2))) (cos((p - q) / &2)):real^2^2`
    SUBST1_TAC THENL
     [REWRITE_TAC[PAIR_ROTATION_DIAGONAL_PRODUCT;
       REAL_ARITH `(p + q) / &2 + (p - q) / &2 = p /\ (p + q) / &2 - (p - q) /
           &2 = q`] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `so2_bi_weight m (f:real^2^2->complex)` THEN
    REWRITE_TAC[so2_bi_weight] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_ARITH `(p + q) / &2 + (p - q) / &2 = p`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `al / Cx(norm(al:complex)) = cexp(ii * Cx p)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(Cx(norm(al:complex)) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
      MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `al:complex` ARG))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN
    CONV_TAC COMPLEX_RING);;

let PAIR_DIAGONAL_PROFILE_SUPPORT = prove
 (`!(f:real^2^2->complex) (r:real).
     smooth_compact_gl2r f /\ &0 < r
     ==> ?V. !v. V <= v
                 ==> f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                                 (r * (sqrt(&1 + v) - sqrt v))) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(b / r:real) pow 2 + &1` THEN X_GEN_TAC `v:real` THEN DISCH_TAC
      THEN
  ABBREV_TAC `z:real^4 = vector[r * (sqrt(&1 + v) + sqrt v); &0; &0;
                                r * (sqrt(&1 + v) - sqrt v)]` THEN
  SUBGOAL_THEN `~((z:real^4) IN k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `norm(z:real^4) <= b` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `abs((z:real^4)$1)` THEN REWRITE_TAC[COMPONENT_LE_NORM] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[VECTOR_4] THEN
    SUBGOAL_THEN `b / r < sqrt(v:real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_RSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= r * sqrt(&1 + v)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC SQRT_POS_LE] THEN
      MP_TAC(SPEC `b / r:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^4` o
    check (is_neg o lhand o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN REWRITE_TAC[VECTOR_4]);;

let PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON = prove
 (`!(s:real^M->bool) (f:real^M->real^N).
     smooth_on s f ==> f continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_on] THEN
  DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
  REWRITE_TAC[ALL; higher_partial] THEN
  MESON_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON]);;

let PAIR_DIAGONAL_PROFILE_CONTINUOUS = prove
 (`!(f:real^2^2->complex) (r:real).
     smooth_compact_gl2r f /\ &0 < r
     ==> (\v:real^1. f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                                 (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))
         continuous_on {v:real^1 | &0 <= drop v}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON o CONJUNCT1)
    ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\v:real^1. f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                  (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))):complex) =
    (\x:real^4. f(ring_mat2 (x$1) (x$2) (x$3) (x$4))) o
    (\v:real^1. vector[r * (sqrt(&1 + drop v) + sqrt(drop v)); &0; &0;
                       r * (sqrt(&1 + drop v) - sqrt(drop v))]:real^4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_4]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4; CONTINUOUS_ON_CONST;
                LIFT_CMUL; LIFT_ADD; LIFT_SUB] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    (MATCH_MP_TAC CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC CONTINUOUS_ON_SUB) THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
    REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_DROP] THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_4; DET_2;
                RING_MAT2_COMPONENT] THEN
    X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `sqrt(&1 + drop v) pow 2 = &1 + drop v /\
                  sqrt(drop v) pow 2 = drop v` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x = (r:real) pow 2 /\ &0 < r pow 2 ==> ~(x = &0)`)
        THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[REAL_POW_LT]] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC REAL_RING]);;

let PAIR_ELLIPTIC_KERNEL_BOUND =
  let CHEB_SIN_MUL_ABS_LE = prove
   (`!n x. abs(sin(&n * x)) <= &n * abs(sin x)`,
    (* Multivariate/transcendentals.ml *)
    ACCEPT_TAC REAL_ABS_SIN_MULTIPLE_LE) in
  prove
   (`!(m:num) (n:num) (th:real) (v:real).
       &0 <= v
       ==> abs((sin th *
                Re((complex(cos th,sqrt(sin th pow 2 + v)) /
                    Cx(sqrt(&1 + v))) pow m) /
                sqrt(sin th pow 2 + v)) *
               (sin(&n * th) / sin th)) <= &n`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `sin th = &0` THENL
     [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_LZERO; REAL_MUL_RZERO;
                      REAL_ABS_0; REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt(sin th pow 2 + v)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `sin th` REAL_LT_SQUARE) THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(sin th) <= sqrt(sin th pow 2 + v)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW2_ABS] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(Re((complex(cos th,sqrt(sin th pow 2 + v)) /
              Cx(sqrt(&1 + v))) pow m)) <= &1`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH lhand (CONJUNCT1(SPEC_ALL COMPLEX_NORM_GE_RE_IM)) o
        lhand o snd) THEN
      MATCH_MP_TAC(REAL_ARITH `(y:real) = &1 ==> x <= y ==> x <= &1`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[complex_norm; RE; IM] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_ADD; REAL_LE_POW_2] THEN
      REWRITE_TAC[REAL_ARITH
                   `(c:real) pow 2 + (s:real) pow 2 + (v:real) =
                    (s pow 2 + c pow 2) + v`;
                  SIN_CIRCLE] THEN
      SUBGOAL_THEN `&0 < sqrt(&1 + v)` ASSUME_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_DIV_REFL;
                   REAL_LT_IMP_NZ; REAL_POW_ONE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `th:real`] CHEB_SIN_MUL_ABS_LE) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(sin th *
       Re((complex(cos th,sqrt(sin th pow 2 + v)) /
           Cx(sqrt(&1 + v))) pow m) /
       sqrt(sin th pow 2 + v)) *
      (sin(&n * th) / sin th) =
      (Re((complex(cos th,sqrt(sin th pow 2 + v)) /
           Cx(sqrt(&1 + v))) pow m) * sin(&n * th)) /
      sqrt(sin th pow 2 + v)`
    SUBST1_TAC THENL
     [MAP_EVERY (fun t -> MP_TAC(MATCH_MP REAL_LT_IMP_NZ (ASSUME t)))
       [`&0 < sqrt(sin th pow 2 + v)`] THEN
      UNDISCH_TAC `~(sin th = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * &n * abs(sin th)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_POS]]);;

let PAIR_ELLIPTIC_KERNEL_CONTINUOUS =
  let CX_RC = prove
   (`!(g:real^(1,1)finite_sum->real) a.
       g real_continuous (at a) ==> (\p. Cx(g p)) continuous (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
  and RC_COMP = prove
   (`!(h:real->real) (g:real^(1,1)finite_sum->real) a.
       (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
       ==> (\p. h(g p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^(1,1)finite_sum. (h:real->real)(g p)) = h o g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
  and RE_RC = prove
   (`!(q:real^(1,1)finite_sum->complex) a.
       q continuous (at a) ==> (\p. Re(q p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^(1,1)finite_sum. Re(q p)) = Re o q`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
                 REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
  and DROPF_RC = prove
   (`!a:real^(1,1)finite_sum. (\p. drop(fstcart p)) real_continuous (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART])
  and DROPS_RC = prove
   (`!a:real^(1,1)finite_sum. (\p. drop(sndcart p)) real_continuous (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]) in
  prove
   (`!(m:num) (c:real) (V:real).
       (\p:real^(1,1)finite_sum.
          Cx(&8 * pi *
             (sin(drop(fstcart p)) *
              Re((complex(cos(drop(fstcart p)),
                          sqrt(sin(drop(fstcart p)) pow 2 +
                               drop(sndcart p))) /
                  Cx(sqrt(&1 + drop(sndcart p)))) pow m) /
              sqrt(sin(drop(fstcart p)) pow 2 + drop(sndcart p))) *
             (sin(c * drop(fstcart p)) / sin(drop(fstcart p)))))
       continuous_on
       (interval(lift(&0),lift pi) PCROSS interval(lift(&0),lift V))`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                LIFT_DROP] THEN
    MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin(drop x)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_TRAD] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC CX_RC;
      MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC DROPF_RC; MATCH_ACCEPT_TAC DROPS_RC;
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_POW;
      MATCH_MP_TAC RE_RC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC RC_COMP THEN CONJ_TAC THENL
       [FIRST(map MATCH_ACCEPT_TAC [REAL_CONTINUOUS_AT_SIN;
          REAL_CONTINUOUS_AT_COS; REAL_CONTINUOUS_AT_SQRT]);
        ALL_TAC]]) THEN
    REWRITE_TAC[NETLIMIT_AT; FSTCART_PASTECART; SNDCART_PASTECART; CX_INJ;
                SQRT_EQ_0] THEN
    MP_TAC(SPEC `sin(drop x)` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC);;

let PAIR_HYPERBOLIC_PLANE_INTEGRAL =
  let PAIR_CAYLEY_PULLBACK = prove
   (`!(G:real->complex) (w:complex).
       Cx(norm(Cx(&1) * ii - ii * --Cx(&1)) pow 2 /
          norm(Cx(&1) + w * --Cx(&1)) pow 4) *
       (if &0 < Im((ii + w * ii) / (Cx(&1) + w * --Cx(&1)))
        then G((Re((ii + w * ii) / (Cx(&1) + w * --Cx(&1))) pow 2 +
                Im((ii + w * ii) / (Cx(&1) + w * --Cx(&1))) pow 2 + &1) /
               (&2 * Im((ii + w * ii) / (Cx(&1) + w * --Cx(&1))))) /
             Cx(Im((ii + w * ii) / (Cx(&1) + w * --Cx(&1)))) pow 2
        else Cx(&0)) =
       (if norm w < &1
        then Cx(&4 / (&1 - norm w pow 2) pow 2) *
             G((&1 + norm w pow 2) / (&1 - norm w pow 2))
        else Cx(&0))`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `w = Cx(&1)` THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_REFL;
        COMPLEX_RING `Cx(&1) + Cx(&1) * --Cx(&1) = Cx(&0)`; complex_div;
        COMPLEX_INV_0; COMPLEX_MUL_RZERO; IM_CX; REAL_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&1 - Re w) pow 2 + Im w pow 2 = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(w = Cx(&1))` THEN
      REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; CONTRAPOS_THM; REAL_SOS_EQ_0] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Re((ii + w * ii) / (Cx(&1) + w * --Cx(&1))) =
        --(&2 * Im w) / ((&1 - Re w) pow 2 + Im w pow 2) /\
      Im((ii + w * ii) / (Cx(&1) + w * --Cx(&1))) =
        (&1 - Re w pow 2 - Im w pow 2) / ((&1 - Re w) pow 2 + Im w pow 2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[complex_div; complex_mul; complex_add; complex_inv;
        complex_neg; ii; RE; IM; RE_CX; IM_CX] THEN
      CONJ_TAC THEN UNDISCH_TAC `~((&1 - Re w) pow 2 + Im w pow 2 = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(Cx(&1) * ii - ii * --Cx(&1)) pow 2 = &4 /\
                  norm(Cx(&1) + w * --Cx(&1)) pow 4 =
                  ((&1 - Re w) pow 2 + Im w pow 2) pow 2 /\
                  norm(w:complex) pow 2 = Re w pow 2 + Im w pow 2`
    (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
     [REWRITE_TAC[COMPLEX_RING `Cx(&1) * ii - ii * --Cx(&1) = Cx(&2) * ii`;
        COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX; REAL_ABS_NUM;
        REAL_RING `(x:real) pow 4 = (x pow 2) pow 2`] THEN
      REWRITE_TAC[COMPLEX_SQNORM; RE_II; IM_II] THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; COMPLEX_MUL_RNEG;
        COMPLEX_MUL_RID; RE_NEG; IM_NEG; RE_CX; IM_CX] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&1 - Re w) pow 2 + Im w pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(w:complex) < &1 <=> Re w pow 2 + Im w pow 2 < &1`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_SQNORM] THEN
      MP_TAC(ISPECL [`norm(w:complex)`; `&1:real`] REAL_LT_SQUARE_ABS) THEN
      REWRITE_TAC[REAL_ABS_NORM; REAL_ABS_NUM; REAL_POW_ONE] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (&1 - Re w pow 2 - Im w pow 2) /
                      ((&1 - Re w) pow 2 + Im w pow 2) <=>
                  Re w pow 2 + Im w pow 2 < &1` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[complex_div; GSYM CX_POW; GSYM CX_INV;
      REWRITE_RULE[GSYM CX_MUL]
       (COMPLEX_RING `Cx a * (g * Cx b) = (Cx a * Cx b) * g`)] THEN
    BINOP_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `Re w pow 2 + Im w pow 2 < &1` THEN
    UNDISCH_TAC `~((&1 - Re w) pow 2 + Im w pow 2 = &0)` THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_DISC_PULLBACK_INTEGRABLE = prove
   (`!(G:real->complex) (C:real).
       (\c. G(drop c)) continuous_on {c:real^1 | &1 <= drop c} /\
       (!c:real. C <= c ==> G c = Cx(&0))
       ==> (\w:complex. if norm w < &1
                        then Cx(&4 / (&1 - norm w pow 2) pow 2) *
                             (G:real->complex)((&1 + norm w pow 2) / (&1 - norm
                                 w pow 2))
                        else Cx(&0)) absolutely_integrable_on (:complex)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `D = max (C:real) (&1)` THEN
    ABBREV_TAC `r = sqrt((D - &1) / (D + &1))` THEN
    SUBGOAL_THEN `&0 <= (D - &1) / (D + &1) /\ (D - &1) / (D + &1) < &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < (D:real) + &1 /\ &1 <= D` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "D" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w:complex. r < norm w /\ norm w < &1
                  ==> (G:real->complex)((&1 + norm w pow 2) / (&1 - norm w pow
                      2)) = Cx(&0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(D - &1) / (D + &1) < norm(w:complex) pow 2` MP_TAC THENL
       [SUBGOAL_THEN `&0 <= r /\ r pow 2 = (D - &1) / (D + &1)`
        STRIP_ASSUME_TAC THENL
         [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2]; ALL_TAC]
             THEN
        FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[ARITH_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < D + &1 /\ &1 <= D /\ (C:real) <= D` STRIP_ASSUME_TAC
          THENL
       [EXPAND_TAC "D" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `norm(w:complex) pow 2 < &1` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[NORM_POS_LE; ARITH_EQ];
        ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `D:real` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(D - &1) / (D + &1) < norm(w:complex) pow 2` THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `f = \w:complex. if norm w < &1
                        then Cx(&4 / (&1 - norm w pow 2) pow 2) *
                             (G:real->complex)((&1 + norm w pow 2) / (&1 - norm
                                 w pow 2))
                        else Cx(&0)` THEN
    SUBGOAL_THEN `&0 <= (r:real) /\ r < &1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SQRT_POS_LE];
        MATCH_MP_TAC REAL_LT_LSQRT THEN ASM_REWRITE_TAC[REAL_POS;
            REAL_POW_ONE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\w:complex. Cx(&4 / (&1 - norm w pow 2) pow 2) *
                   (G:real->complex)((&1 + norm w pow 2) / (&1 - norm w pow 2)))
      continuous_on ball(vec 0,&1)` ASSUME_TAC THENL
     [SUBGOAL_THEN `!w:complex. w IN ball(vec 0,&1)
                    ==> ~(Cx(&1) - Cx(norm w) pow 2 = Cx(&0))` ASSUME_TAC THENL
       [REWRITE_TAC[IN_BALL_0; GSYM CX_POW; GSYM CX_SUB; CX_INJ] THEN
        GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `(x:real) < &1 ==> ~(&1 - x = &0)`) THEN
        MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[NORM_POS_LE; ARITH_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `(\w:complex. Cx(norm w)) continuous_on ball(vec 0,&1)`
      ASSUME_TAC THENL
       [SIMP_TAC[CONTINUOUS_ON_CX_NORM; CONTINUOUS_ON_ID];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[CX_DIV; CX_SUB; CX_POW] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
        ASM_SIMP_TAC[CONTINUOUS_ON_CONST; COMPLEX_POW_EQ_0; ARITH_EQ] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUB THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
            THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\w:complex. (G:real->complex)((&1 + norm w pow 2) / (&1 - norm w pow
           2))) =
        (\c. (G:real->complex)(drop c)) o
        (\w. lift((&1 + norm w pow 2) / (&1 - norm w pow 2)))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC I [GSYM CONTINUOUS_ON_CX_LIFT] THEN
        REWRITE_TAC[CX_DIV; CX_SUB; CX_ADD; CX_POW] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN
        (MATCH_MP_TAC CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC CONTINUOUS_ON_SUB)
            THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `{c:real^1 | &1 <= drop c}` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_BALL_0; IN_ELIM_THM;
          LIFT_DROP] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `norm(w:complex) pow 2 < &1` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[NORM_POS_LE;
             ARITH_EQ];
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN
        MP_TAC(ISPEC `norm(w:complex)` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[CONTINUOUS_ON_EQ_CONTINUOUS_AT;
      OPEN_BALL] `!g:complex->complex. g continuous_on ball(vec 0,&1)
                  ==> !z. z IN ball(vec 0,&1) ==> g continuous at z`)) THEN
    REWRITE_TAC[IN_BALL_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:complex->complex) continuous_on (:complex)` ASSUME_TAC
        THENL
     [SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
      X_GEN_TAC `z:complex` THEN ASM_CASES_TAC `norm(z:complex) < &1` THENL
       [MATCH_MP_TAC CONTINUOUS_TRANSFORM_WITHIN_OPEN THEN
        EXISTS_TAC `\w:complex. Cx(&4 / (&1 - norm w pow 2) pow 2) *
                                (G:real->complex)((&1 + norm w pow 2) / (&1 -
                                    norm w pow 2))` THEN
        EXISTS_TAC `ball(vec 0:complex,&1)` THEN
        ASM_REWRITE_TAC[OPEN_BALL; IN_BALL_0] THEN CONJ_TAC THENL
         [EXPAND_TAC "f" THEN SIMP_TAC[IN_BALL_0];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC CONTINUOUS_TRANSFORM_WITHIN_OPEN THEN
        EXISTS_TAC `\w:complex. Cx(&0)` THEN
        EXISTS_TAC `{w:complex | r < norm w}` THEN
        REWRITE_TAC[CONTINUOUS_CONST; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
         [SUBGOAL_THEN `{w:complex | r < norm w} = (:complex) DIFF cball(vec
             0,r)`
          SUBST1_TAC THENL
           [REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNIV; IN_CBALL_0; IN_ELIM_THM]
               THEN
            REAL_ARITH_TAC;
            SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL]];
          ASM_REAL_ARITH_TAC;
          X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "f" THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:complex->complex) = (\x:complex. if x IN
         interval[complex(--(&1),--(&1)),complex(&1,&1)]
                       then f x else vec 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~(w IN interval[complex(--(&1),--(&1)),complex(&1,&1)])` THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF;
        RE; IM] THEN
      MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]]) in
  let PAIR_RADIAL_MAP_DERIVATIVE = prove
   (`!x:real^1. x IN interval(vec 0,vec 1)
         ==> ((\r:real^1. lift((&1 + drop r pow 2) / (&1 - drop r pow 2)))
              has_vector_derivative
              lift(&4 * drop x / (&1 - drop x pow 2) pow 2))
             (at x within interval(vec 0,vec 1))`,
    GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    SUBGOAL_THEN `~(&1 - drop x pow 2 = &0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `(x:real) < &1 ==> ~(&1 - x = &0)`) THEN
      MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV
     `((\t. (&1 + t pow 2) / (&1 - t pow 2)) has_real_derivative f)
      (atreal (drop x))`)) THEN
    ASM_REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `~(&1 - drop x pow 2 = &0)` THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_RADIAL_SUBSTITUTION = prove
   (`!(G:real->complex) (C:real).
       (\c. G(drop c)) continuous_on {c:real^1 | &1 <= drop c} /\
       (!c:real. C <= c ==> G c = Cx(&0))
       ==> (\r:real^1. drop r % (if drop r < &1
              then Cx(&4 / (&1 - drop r pow 2) pow 2) *
                   G((&1 + drop r pow 2) / (&1 - drop r pow 2))
              else Cx(&0))) absolutely_integrable_on {r:real^1 | &0 <= drop r}
                  /\
           integral {r:real^1 | &0 <= drop r}
            (\r. drop r % (if drop r < &1
              then Cx(&4 / (&1 - drop r pow 2) pow 2) *
                   G((&1 + drop r pow 2) / (&1 - drop r pow 2))
              else Cx(&0))) =
           integral {c:real^1 | &1 < drop c} (\c. G(drop c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\c:real^1. (G:real->complex)(drop c))
                  absolutely_integrable_on {c:real^1 | &1 < drop c}`
    ASSUME_TAC THENL
     [ABBREV_TAC `(D:real) = max C (&1) + &1` THEN
      MP_TAC(BETA_RULE(ISPECL [`\c:real^1. (G:real->complex)(drop c)`;
        `{c:real^1 | &1 < drop c}`] ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(\x:real^1. if x IN {c:real^1 | &1 < drop c}
                    then (G:real->complex)(drop x) else vec 0) =
        (\x. if x IN interval(lift(&1),lift D) then G(drop x) else vec 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `c:real^1` THEN ASM_CASES_TAC `&1 < drop c` THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
            ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "D" THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[BETA_RULE(ISPECL [`\c:real^1. (G:real->complex)(drop c)`;
        `interval(lift(&1),lift D)`] ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV)] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `interval[lift(&1),lift D]` THEN
      REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED; LEBESGUE_MEASURABLE_INTERVAL]
          THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{c:real^1 | &1 <= drop c}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\c:real^1. (G:real->complex)(drop c)`;
                   `\r:real^1. lift((&1 + drop r pow 2) / (&1 - drop r pow 2))`;
                   `\x. &4 * x / (&1 - x pow 2) pow 2`;
                   `interval(vec 0:real^1,vec 1)`;
                   `integral {c:real^1 | &1 < drop c}
                      (\c. (G:real->complex)(drop c))`]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_INTERVAL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_EQ] THEN
        MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM DROP_EQ] THEN MATCH_MP_TAC REAL_POW_EQ THEN
        EXISTS_TAC `2` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_EQ] THEN
        SUBGOAL_THEN `drop x pow 2 < &1 /\ drop y pow 2 < &1` STRIP_ASSUME_TAC
        THENL
         [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_1_LT THEN
          ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `(&1 + drop x pow 2) / (&1 - drop x pow 2) =
                     (&1 + drop y pow 2) / (&1 - drop y pow 2)` THEN
        ASM_SIMP_TAC[REAL_FIELD `~(a = &0) /\ ~(b = &0)
                       ==> (x / a = y / b <=> x * b = y * a)`;
                     REAL_ARITH `(x:real) < &1 ==> ~(&1 - x = &0)`] THEN
        REAL_ARITH_TAC;
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        MATCH_ACCEPT_TAC PAIR_RADIAL_MAP_DERIVATIVE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\r:real^1. lift((&1 + drop r pow 2) / (&1 - drop r pow 2)))
            (interval(vec 0,vec 1)) = {c:real^1 | &1 < drop c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTERVAL_1; DROP_VEC; IN_ELIM_THM]
         THEN
      X_GEN_TAC `c:real^1` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `&0 < drop x pow 2 /\ drop x pow 2 < &1` STRIP_ASSUME_TAC
        THENL
         [ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
          ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN
        EXISTS_TAC `lift(sqrt((drop c - &1) / (drop c + &1)))` THEN
        REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `&0 < (drop c - &1) / (drop c + &1) /\
                      (drop c - &1) / (drop c + &1) < &1` STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
            ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&1 < (c:real) ==> &0 < c +
                &1`]
                THEN
            ASM_REAL_ARITH_TAC];
          ALL_TAC] THEN
        ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; SQRT_POS_LT] THEN CONJ_TAC
            THENL
         [REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN
          MATCH_MP_TAC(REAL_FIELD `&1 < c ==> c = (&1 + (c - &1) / (c + &1)) /
                                    (&1 - (c - &1) / (c + &1))`) THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_LT_LSQRT THEN
          ASM_REWRITE_TAC[REAL_POS; REAL_POW_ONE]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
    SUBGOAL_THEN
     `!r:real^1. (if r IN {r:real^1 | &0 <= drop r}
                  then drop r % (if drop r < &1
                     then Cx(&4 / (&1 - drop r pow 2) pow 2) *
                          (G:real->complex)((&1 + drop r pow 2) / (&1 - drop r
                              pow 2))
                     else Cx(&0)) else vec 0) =
                 (if r IN interval(vec 0,vec 1)
                  then abs(&4 * drop r / (&1 - drop r pow 2) pow 2) %
                       G((&1 + drop r pow 2) / (&1 - drop r pow 2))
                  else vec 0)`
    (fun th -> REWRITE_TAC[th] THEN
               RULE_ASSUM_TAC(ONCE_REWRITE_RULE
                 [GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                  GSYM INTEGRAL_RESTRICT_UNIV]) THEN
               RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[]) THEN
    X_GEN_TAC `r:real^1` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; DROP_VEC]
        THEN
    ASM_CASES_TAC `&0 < drop r /\ drop r < &1` THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `drop r pow 2 < &1` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_1_LT THEN ASM_SIMP_TAC[ARITH_EQ; REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= &4 * drop r / (&1 - drop r pow 2) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]
           THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[GSYM REAL_ABS_REFL] th])]
            THEN
      REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `drop r = &0` THEN
      ASM_REWRITE_TAC[VECTOR_MUL_LZERO] THEN
      SUBGOAL_THEN `~(drop r < &1)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]]])
           in
  let PAIR_CAST_PASTECART = prove
   (`!x y:real^1.
          (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2] THEN
    SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
             drop]) in
  let PAIR_CAST_SURJ = prove
   (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
           (:real^(1,1)finite_sum) = (:complex)`,
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
    EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
    REWRITE_TAC[PAIR_CAST_PASTECART; LIFT_DROP; COMPLEX_EQ; RE; IM]) in
  let PAIR_CAST_DIMINDEX = prove
   (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC) in
  let PAIR_COMPLEX_FUBINI = prove
   (`!h:complex->real^N.
          h absolutely_integrable_on (:complex)
          ==> negligible {y | ~((\x. h(complex(drop x,drop y)))
                                absolutely_integrable_on (:real^1))} /\
              (\y. integral (:real^1) (\x. h(complex(drop x,drop y))))
              absolutely_integrable_on (:real^1) /\
              integral (:real^1)
                (\y. integral (:real^1) (\x. h(complex(drop x,drop y)))) =
              integral (:complex) h`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
      FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
    REWRITE_TAC[PAIR_CAST_PASTECART] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                     `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
      REWRITE_TAC[PAIR_CAST_DIMINDEX; PERMUTES_I; I_THM; PAIR_CAST_SURJ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
    REWRITE_TAC[PAIR_CAST_DIMINDEX; PERMUTES_I; I_THM; PAIR_CAST_SURJ] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(G:real->complex) (C:real).
       (\c. G(drop c)) continuous_on {c:real^1 | &1 <= drop c} /\
       (!c:real. C <= c ==> G c = Cx(&0))
       ==> integral {y:real^1 | &0 < drop y}
             (\y. integral (:real^1)
                (\x. G((drop x pow 2 + drop y pow 2 + &1) / (&2 * drop y)) /
                     Cx(drop y) pow 2)) =
           Cx(&2 * pi) * integral {c:real^1 | &1 < drop c} (\c. G(drop c))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PAIR_RADIAL_SUBSTITUTION) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PAIR_DISC_PULLBACK_INTEGRABLE) THEN
    ABBREV_TAC `h = \z:complex. if &0 < Im z
       then (G:real->complex)((Re z pow 2 + Im z pow 2 + &1) / (&2 * Im z)) /
            Cx(Im z) pow 2 else Cx(&0)` THEN
    ABBREV_TAC `f = \w:complex. if norm w < &1
       then Cx(&4 / (&1 - norm w pow 2) pow 2) *
            (G:real->complex)((&1 + norm w pow 2) / (&1 - norm w pow 2))
       else Cx(&0)` THEN
    MP_TAC(ISPECL [`Cx(&1)`; `ii`; `--Cx(&1)`; `ii`; `h:complex->complex`]
      INTEGRAL_MOEBIUS_SUBSTITUTION_COMPLEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_RING `Cx(&1) * ii - ii * --Cx(&1) = Cx(&2) * ii`;
        COMPLEX_ENTIRE; II_NZ; CX_INJ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. Cx(norm(Cx(&1) * ii - ii * --Cx(&1)) pow 2 /
              norm(Cx(&1) + z * --Cx(&1)) pow 4) *
           (h:complex->complex)((ii + z * ii) / (Cx(&1) + z * --Cx(&1)))) = f`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
      EXPAND_TAC "h" THEN EXPAND_TAC "f" THEN REWRITE_TAC[PAIR_CAYLEY_PULLBACK];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[TAUT `a /\ (a ==> b) <=> a /\ b`] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `h:complex->complex` PAIR_COMPLEX_FUBINI) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `integral {y:real^1 | &0 < drop y}
        (\y. integral (:real^1)
           (\x. (G:real->complex)((drop x pow 2 + drop y pow 2 + &1) /
                                  (&2 * drop y)) / Cx(drop y) pow 2)) =
      integral (:real^1)
        (\y. integral (:real^1) (\x. (h:complex->complex)(complex(drop x,drop
            y))))`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `y:real^1`
          THEN
      EXPAND_TAC "h" THEN REWRITE_TAC[RE; IM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `integral (:complex) (f:complex->complex) =
                 integral (:complex) (h:complex->complex)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPEC `f:complex->complex` FUBINI_POLAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (SUBST1_TAC o SYM))) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral {r:real^1 | &0 <= drop r}
       (\r. Cx(&2 * pi) * (drop r % (if drop r < &1
              then Cx(&4 / (&1 - drop r pow 2) pow 2) *
                   (G:real->complex)((&1 + drop r pow 2) / (&1 - drop r pow 2))
              else Cx(&0))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN EXPAND_TAC "f" THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II; REAL_MUL_RID]
          THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
      REWRITE_TAC[INTEGRAL_CONST] THEN
      SIMP_TAC[CONTENT_1; DROP_VEC; LIFT_DROP; PI_POS; REAL_LT_IMP_LE;
        REAL_ARITH `&0 < pi ==> &0 <= &2 * pi`] THEN
      REWRITE_TAC[REAL_SUB_RZERO; COMPLEX_CMUL];
      ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL;
          ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

let PAIR_ELLIPTIC_INTEGRAND_FORMULA =
  let PAIR_UPPER_CONJ_ROTATION = prove
   (`!x y r th:real.
       ~(y = &0)
       ==> ring_mat2 y x (&0) (&1) **
           ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th) **
           matrix_inv(ring_mat2 y x (&0) (&1)):real^2^2 =
           ring_mat2 (r * cos th - x * r * sin th / y)
                     (r * sin th * (x pow 2 + y pow 2) / y)
                     (--(r * sin th) / y)
                     (r * cos th + x * r * sin th / y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `mat 1:real^2^2 = ring_mat2 (&1) (&0) (&0) (&1)` ASSUME_TAC
        THENL
     [SIMP_TAC[CART_EQ; mat; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
               RING_MAT2_COMPONENT; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `matrix_inv(ring_mat2 y x (&0) (&1):real^2^2) =
      ring_mat2 (inv y) (--(x / y)) (&0) (&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
      ASM_REWRITE_TAC[PAIR_RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN
      UNDISCH_TAC `~((y:real) = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[PAIR_RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN
    UNDISCH_TAC `~((y:real) = &0)` THEN CONV_TAC REAL_FIELD) in
  let PAIR_ELLIPTIC_POINT_FORMULA = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (th:real) (x:real) (y:real)
      (C:real) (v:real).
       so2_bi_weight m f /\ &0 < r /\ &0 < y /\
       (x pow 2 + y pow 2 + &1) / (&2 * y) = C /\
       sin th pow 2 * (C pow 2 - &1) = v
       ==> f(ring_mat2 y x (&0) (&1) **
             ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th)
                 **
             matrix_inv(ring_mat2 y x (&0) (&1))) =
           (complex(cos th,sin th * C) / Cx(sqrt(&1 + v))) pow m *
           f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                       (r * (sqrt(&1 + v) - sqrt v)))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PAIR_UPPER_CONJ_ROTATION; REAL_LT_IMP_NZ]
        THEN
    SUBGOAL_THEN `&1 <= (C:real)` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < (y:real) ==> &0 < &2 * y`]
          THEN
      MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `(y:real) - &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (v:real)` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPECL [`2`; `&1:real`; `C:real`] REAL_POW_LE2) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex(((r * cos th - x * r * sin th / y) +
               (r * cos th + x * r * sin th / y)) / &2,
              ((r * sin th * (x pow 2 + y pow 2) / y) - --(r * sin th) / y) /
                  &2) =
      Cx r * complex(cos th,sin th * C)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_MUL_CX; IM_MUL_CX] THEN
      EXPAND_TAC "C" THEN UNDISCH_TAC `&0 < (y:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(complex(cos th,sin th * C)) = sqrt(&1 + v)` ASSUME_TAC
        THENL
     [REWRITE_TAC[complex_norm; RE; IM] THEN AP_TERM_TAC THEN
      EXPAND_TAC "v" THEN MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(complex(((r * cos th - x * r * sin th / y) -
                    (r * cos th + x * r * sin th / y)) / &2,
                   --(((r * sin th * (x pow 2 + y pow 2) / y) +
                       --(r * sin th) / y) / &2))) = r * sqrt v`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_norm; RE; IM] THEN
      SUBGOAL_THEN `r * sqrt v = sqrt(r pow 2 * v)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
      AP_TERM_TAC THEN EXPAND_TAC "v" THEN EXPAND_TAC "C" THEN
      UNDISCH_TAC `&0 < (y:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:num`; `f:real^2^2->complex`;
       `r * cos th - x * r * sin th / y`; `r * sin th * (x pow 2 + y pow 2) /
           y`;
       `--(r * sin th) / y`; `r * cos th + x * r * sin th / y`]
       PAIR_WEIGHT_DIAGONAL_FORMULA) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `abs (r:real) = r /\ &0 < sqrt(&1 + v)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC SQRT_POS_LT] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM; CX_INJ] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN
      SUBGOAL_THEN `~(Cx r = Cx(&0)) /\ ~(Cx(sqrt(&1 + v)) = Cx(&0))` MP_TAC
          THENL
       [REWRITE_TAC[CX_INJ] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
        ASM_REWRITE_TAC[];
        CONV_TAC COMPLEX_FIELD];
      AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN REAL_ARITH_TAC]) in
  prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (th:real) (x:real) (y:real)
      (C:real) (v:real).
       so2_bi_weight m f /\ &0 < r /\ &0 < y /\
       (x pow 2 + y pow 2 + &1) / (&2 * y) = C /\
       sin th pow 2 * (C pow 2 - &1) = v
       ==> f(ring_mat2 y x (&0) (&1) **
             ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th)
                 **
             matrix_inv(ring_mat2 y x (&0) (&1))) +
           f(ring_mat2 y x (&0) (&1) **
             ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th)))
                       (r * cos(--th)) **
             matrix_inv(ring_mat2 y x (&0) (&1))) =
           Cx(&2 * Re((complex(cos th,sin th * C) / Cx(sqrt(&1 + v))) pow m)) *
           f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                       (r * (sqrt(&1 + v) - sqrt v)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `th:real`; `x:real`;
                  `y:real`; `C:real`; `v:real`] PAIR_ELLIPTIC_POINT_FORMULA)
                      THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `--th:real`;
        `x:real`;
                  `y:real`; `C:real`; `v:real`] PAIR_ELLIPTIC_POINT_FORMULA)
                      THEN
    ASM_REWRITE_TAC[SIN_NEG; COS_NEG; REAL_POW_NEG; ARITH] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `complex(cos th,--(sin th) * C) / Cx(sqrt(&1 + v)) =
      cnj(complex(cos th,sin th * C) / Cx(sqrt(&1 + v)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CNJ_DIV; CNJ_CX] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CNJ_POW; COMPLEX_ADD_CNJ]);;

let PAIR_ELLIPTIC_PROFILE_CONTINUOUS = prove
 (`!(m:num) (f:real^2^2->complex) (r:real) (t:real).
     smooth_compact_gl2r f /\ &0 < r
     ==> (\w:real^1.
            Cx(&2 * Re((complex(cos t,sqrt(sin t pow 2 + drop w)) /
                        Cx(sqrt(&1 + drop w))) pow m)) *
            f(ring_mat2 (r * (sqrt(&1 + drop w) + sqrt(drop w))) (&0)
                        (&0) (r * (sqrt(&1 + drop w) - sqrt(drop w)))))
         continuous_on {w:real^1 | &0 <= drop w}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  ASM_SIMP_TAC[PAIR_DIAGONAL_PROFILE_CONTINUOUS] THEN
  SUBGOAL_THEN
   `!(q:real^1->complex) s. q continuous_on s
        ==> (\w. Cx(&2 * Re(q w))) continuous_on s`
  MATCH_MP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1 COMPLEX_ADD_CNJ)] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`q:real^1->complex`; `cnj`; `s:real^1->bool`]
      CONTINUOUS_ON_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF; CONTINUOUS_ON_CNJ];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_TRAD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL;
    ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM; CX_INJ; SQRT_EQ_0] THEN REAL_ARITH_TAC] THEN
  REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
  REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_DROP] THEN
  SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID]);;

let PAIR_ELLIPTIC_SLICE_FORMULA =
  let PAIR_ELLIPTIC_REDUCTION2 = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (th:real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\ &0 < sin th
       ==> (\v:real^1. Cx(sin th *
                        Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
                            Cx(sqrt(&1 + drop v))) pow m) /
                        sqrt(sin th pow 2 + drop v)) *
                     f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                                 (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))
           absolutely_integrable_on {v:real^1 | &0 < drop v} /\
           elliptic_transform f r th =
           Cx(&8 * pi) *
           integral {v:real^1 | &0 < drop v}
             (\v. Cx(sin th *
                     Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
                         Cx(sqrt(&1 + drop v))) pow m) /
                     sqrt(sin th pow 2 + drop v)) *
                  f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                              (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `H = \w:real. Cx(&2 * Re((complex(cos th,sqrt(sin th pow 2 + w)) /
                               Cx(sqrt(&1 + w))) pow m)) *
                   f(ring_mat2 (r * (sqrt(&1 + w) + sqrt w)) (&0) (&0)
                               (r * (sqrt(&1 + w) - sqrt w))):complex` THEN
    SUBGOAL_THEN `(\v:real^1. (H:real->complex)(drop v)) continuous_on
                  {v:real^1 | &0 <= drop v}` ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN ASM_SIMP_TAC[PAIR_ELLIPTIC_PROFILE_CONTINUOUS];
      ALL_TAC] THEN
    MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
      PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V:real`) THEN
    ABBREV_TAC `X0 = &1 + abs V / sin th pow 2` THEN
    SUBGOAL_THEN `&0 < sin th pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:real. X0 <= c
               ==> (H:real->complex)(--(sin th pow 2) + sin th pow 2 * c pow 2)
                   =
                   Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:real` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
      REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `&0 <= abs V / sin th pow 2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `abs V <= (c - &1) * sin th pow 2` MP_TAC THENL
       [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC]
           THEN
      SUBGOAL_THEN `&0 <= sin th pow 2 * c * (c - &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:real. &0 <= c
         ==> Cx(&2 * Re((complex(cos th,sin th * c) /
                         Cx(sqrt(&1 + sin th pow 2 * (c pow 2 - &1)))) pow m)) *
             f(ring_mat2 (r * (sqrt(&1 + sin th pow 2 * (c pow 2 - &1)) +
                               sqrt(sin th pow 2 * (c pow 2 - &1)))) (&0) (&0)
                         (r * (sqrt(&1 + sin th pow 2 * (c pow 2 - &1)) -
                               sqrt(sin th pow 2 * (c pow 2 - &1))))) =
             (H:real->complex)(--(sin th pow 2) + sin th pow 2 * c pow 2)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:real` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
      REWRITE_TAC[REAL_ARITH `--(s:real) + s * c = s * (c - &1)`] THEN
      SUBGOAL_THEN `sqrt(sin th pow 2 + sin th pow 2 * (c pow 2 - &1)) =
                    sin th * c` (fun t -> REWRITE_TAC[t]) THEN
      MATCH_MP_TAC SQRT_UNIQUE THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:real->complex`; `--(sin th pow 2)`; `sin th pow 2`;
                   `&1:real`; `X0:real`] PAIR_QUADRATIC_SUBSTITUTION) THEN
    REWRITE_TAC[REAL_ARITH `--(s:real) + s * &1 pow 2 = &0`; REAL_POS] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v:real^1. v IN {v:real^1 | &0 < drop v}
         ==> Cx(sin th pow 2) *
             (Cx(inv(&2 * sqrt(sin th pow 2 * (drop v - --(sin th pow 2))))) *
              (H:real->complex)(drop v)) =
             Cx(sin th *
                       Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
                           Cx(sqrt(&1 + drop v))) pow m) /
                       sqrt(sin th pow 2 + drop v)) *
                    f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                                (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
      EXPAND_TAC "H" THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `&0 < sqrt(sin th pow 2 + drop v)` ASSUME_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `sqrt(sin th pow 2 * (drop v - --(sin th pow 2))) =
                    sin th * sqrt(sin th pow 2 + drop v)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `v - --s:real = s + v`] THEN
        ASM_SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; REAL_LT_IMP_LE; POW_2_SQRT];
        ALL_TAC] THEN
      MAP_EVERY (fun t -> MP_TAC(MATCH_MP REAL_LT_IMP_NZ (ASSUME t)))
       [`&0 < sin th`; `&0 < sqrt(sin th pow 2 + drop v)`] THEN
      CONV_TAC REAL_FIELD;
        ALL_TAC] THEN

    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\v:real^1. Cx(sin th pow 2) *
        (Cx(inv(&2 * sqrt(sin th pow 2 * (drop v - --(sin th pow 2))))) *
         (H:real->complex)(drop v))` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[elliptic_transform] THEN
    SUBGOAL_THEN
     `integral {y:real^1 | &0 < drop y}
        (\y. integral (:real^1)
           (\x. (f(ring_mat2 (drop y) (drop x) (&0) (&1) **
                   ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
                             (r * cos th) **
                   matrix_inv(ring_mat2 (drop y) (drop x) (&0) (&1))) +
                 f(ring_mat2 (drop y) (drop x) (&0) (&1) **
                   ring_mat2 (r * cos(--th)) (r * sin(--th))
                             (--(r * sin(--th))) (r * cos(--th)) **
                   matrix_inv(ring_mat2 (drop y) (drop x) (&0) (&1)))) /
                Cx(drop y) pow 2)) =
      integral {y:real^1 | &0 < drop y}
        (\y. integral (:real^1)
           (\x. (\c. (H:real->complex)
                       (--(sin th pow 2) + sin th pow 2 * c pow 2))
                  ((drop x pow 2 + drop y pow 2 + &1) / (&2 * drop y)) /
                Cx(drop y) pow 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `th:real`;
        `drop x`; `drop y`;
        `(drop x pow 2 + drop y pow 2 + &1) / (&2 * drop y)`;
        `sin th pow 2 *
         (((drop x pow 2 + drop y pow 2 + &1) / (&2 * drop y)) pow 2 - &1)`]
        PAIR_ELLIPTIC_INTEGRAND_FORMULA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      MP_TAC(SPEC `drop x` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `drop y` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\c:real. (H:real->complex)
                      (--(sin th pow 2) + sin th pow 2 * c pow 2)`; `X0:real`]
      PAIR_HYPERBOLIC_PLANE_INTEGRAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\c:real^1. (H:real->complex)
                      (--(sin th pow 2) + sin th pow 2 * drop c pow 2)) =
        (\v:real^1. H(drop v)) o
        (\c:real^1. lift(--(sin th pow 2) + sin th pow 2 * drop c pow 2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REWRITE_TAC[LIFT_ADD; LIFT_CMUL; REAL_POW_2; LIFT_DROP] THEN
        MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
            THEN
        MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
        FIRST_X_ASSUM(MATCH_MP_TAC o
          MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
        X_GEN_TAC `c:real^1` THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= (s:real) * ((c - &1) * (c + &1)) ==> &0 <= --s + s * c pow 2`)
             THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM(ASSUME
       `integral {v:real^1 | &0 < drop v}
          (\v. Cx(inv(&2 * sqrt(sin th pow 2 * (drop v - --(sin th pow 2))))) *
               (H:real->complex)(drop v)) =
        integral {x:real^1 | &1 < drop x}
          (\x. H(--(sin th pow 2) + sin th pow 2 * drop x pow 2))`)] THEN
    MATCH_MP_TAC(prove
     (`!a b s2. b = Cx(s2) * a
                ==> Cx(&4 * s2) * (Cx(&2 * pi) * a) = Cx(&8 * pi) * b`,
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CX_MUL] THEN
      CONV_TAC COMPLEX_RING)) THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]) in
  prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (th:real) (V:real) (U:real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\ &0 <= sin th /\
       &0 < V /\
       (!v. V <= v ==> f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                                   (r * (sqrt(&1 + v) - sqrt v))) = Cx(&0))
       ==> elliptic_transform f r th * Cx U =
           integral (interval[lift(&0),lift V])
             (\v. f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                   (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
                  Cx(&8 * pi * (sin th *
          Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
              Cx(sqrt(&1 + drop v))) pow m) /
          sqrt(sin th pow 2 + drop v)) * U))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `sin th = &0` THENL
     [ASM_REWRITE_TAC[elliptic_transform; REAL_MUL_LZERO; REAL_MUL_RZERO;
                      REAL_POW_2; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
        THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `th:real`]
      PAIR_ELLIPTIC_REDUCTION2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(\v:real^1. Cx(sin th *
          Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
              Cx(sqrt(&1 + drop v))) pow m) /
          sqrt(sin th pow 2 + drop v)) *
        f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                   (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))`; `V:real`]
                       (prove
     (`!(G:real^1->complex) V.
         &0 < V /\ (!v. V <= drop v ==> G v = Cx(&0))
         ==> integral {v:real^1 | &0 < drop v} G =
             integral (interval[lift(&0),lift V]) G`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INTEGRAL_OPEN_INTERVAL] THEN
      ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `v:real^1` THEN ASM_CASES_TAC `V <= drop v` THEN
      ASM_REWRITE_TAC[GSYM REAL_NOT_LE] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0]))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(\v:real^1. Cx(sin th *
          Re((complex(cos th,sqrt(sin th pow 2 + drop v)) /
              Cx(sqrt(&1 + drop v))) pow m) /
          sqrt(sin th pow 2 + drop v)) *
        f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                   (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))
                       absolutely_integrable_on interval[lift(&0),lift V]`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `{v:real^1 | &0 < drop v}` THEN
      ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_INTERVAL; SUBSET; IN_INTERVAL_1;
                      IN_ELIM_THM; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL; GSYM INTEGRAL_COMPLEX_RMUL;
                 INTEGRABLE_COMPLEX_LMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]
                     THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let PAIR_ELLIPTIC_SWAP =
  let PAIR_FUBINI_BOUNDED_KERNEL = prove
   (`!(K:real^1->real^1->complex) (h:real^1->complex)
      (a:real^1) (b:real^1) (c:real^1) (d:real^1) (B:real).
       (\p:real^(1,1)finite_sum. K (fstcart p) (sndcart p)) continuous_on
         (interval(a,b) PCROSS interval(c,d)) /\
       (!x v. x IN interval[a,b] /\ v IN interval[c,d] ==> norm(K x v) <= B) /\
       h continuous_on interval[c,d]
       ==> integral (interval[a,b])
             (\x. integral (interval[c,d]) (\v. h v * K x v)) =
           integral (interval[c,d])
             (\v. integral (interval[a,b]) (\x. h v * K x v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `S = interval[a:real^1,b] PCROSS interval[c:real^1,d]` THEN
    SUBGOAL_THEN
     `(\p:real^(1,1)finite_sum. (h:real^1->complex)(sndcart p) *
         (K:real^1->real^1->complex) (fstcart p) (sndcart p))
      absolutely_integrable_on S`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      MP_TAC(ISPECL [`( * ):complex->complex->complex`;
        `\p:real^(1,1)finite_sum. (K:real^1->real^1->complex) (fstcart p)
            (sndcart p)`;
        `\p:real^(1,1)finite_sum. (h:real^1->complex)(sndcart p)`;
        `S:real^(1,1)finite_sum->bool`]
        ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
      REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE_SET) THEN
        EXISTS_TAC `interval(a:real^1,b) PCROSS interval(c:real^1,d)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
          EXISTS_TAC
           `((interval[a:real^1,b] DIFF interval(a,b)) PCROSS
               interval[c:real^1,d])
            UNION (interval[a,b] PCROSS (interval[c,d] DIFF interval(c,d)))`
                THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC NEGLIGIBLE_UNION THEN
            REWRITE_TAC[NEGLIGIBLE_PCROSS; NEGLIGIBLE_FRONTIER_INTERVAL];
            EXPAND_TAC "S" THEN
            MP_TAC(ISPECL [`a:real^1`; `b:real^1`] INTERVAL_OPEN_SUBSET_CLOSED)
                THEN
            MP_TAC(ISPECL [`c:real^1`; `d:real^1`] INTERVAL_OPEN_SUBSET_CLOSED)
                THEN
            REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; FORALL_PASTECART;
                        PASTECART_IN_PCROSS] THEN
            SMT_TAC[]];
          MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
              THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
          MATCH_MP_TAC OPEN_PCROSS THEN REWRITE_TAC[OPEN_INTERVAL]];
        REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
        EXISTS_TAC `abs (B:real) + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC;
            ALL_TAC]
            THEN
        EXPAND_TAC "S" THEN
        REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `(x:real) <= B ==> x <= abs B + &1`) THEN
        ASM_SIMP_TAC[];
        EXPAND_TAC "S" THEN REWRITE_TAC[PCROSS_INTERVAL] THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
        REWRITE_TAC[GSYM PCROSS_INTERVAL] THEN
        SUBGOAL_THEN
         `(\p:real^(1,1)finite_sum. (h:real^1->complex)(sndcart p)) =
          h o sndcart`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval[c:real^1,d]` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS;
                      SNDCART_PASTECART] THEN SIMP_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `\p:real^(1,1)finite_sum. if p IN S
        then (h:real^1->complex)(sndcart p) *
             (K:real^1->real^1->complex) (fstcart p) (sndcart p)
        else vec 0` FUBINI_INTEGRAL_SWAP) THEN
    ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    EXPAND_TAC "S" THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    SUBGOAL_THEN
     `!x:real^1. integral (:real^1)
        (\y. if x IN interval[a,b] /\ y IN interval[c,d]
             then (h:real^1->complex) y * (K:real^1->real^1->complex) x y
             else vec 0) =
        if x IN interval[a,b] then integral (interval[c,d]) (\y. h y * K x y)
        else vec 0`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:real^1. integral (:real^1)
        (\x. if x IN interval[a,b] /\ y IN interval[c,d]
             then (h:real^1->complex) y * (K:real^1->real^1->complex) x y
             else vec 0) =
        if y IN interval[c,d] then integral (interval[a,b]) (\x. h y * K x y)
        else vec 0`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRAL_0];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]) in
    let ABS_LE_LEMMA = prove
     (`!(p:real) (z:real) (n:real).
        &0 < p /\ abs z <= n ==> abs(&8 * p * z) <= &8 * p * n`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; ARITH;
                   REAL_ARITH `&0 < (p:real) ==> abs p = p`]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (r:real) (j:num) (V:real).
         smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\ 1 <= j /\
         &0 < V /\
         (!v. V <= v ==> f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                                     (r * (sqrt(&1 + v) - sqrt v))) = Cx(&0))
         ==> integral (interval[lift(&0),lift pi])
               (\th:real^1. elliptic_transform f r (drop th) *
                            Cx(sin((&j - &1) * drop th) / sin(drop th))) =
             integral (interval[lift(&0),lift V])
               (\v:real^1. integral (interval[lift(&0),lift pi])
                 (\th:real^1.
                    f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                      (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
                    Cx(&8 * pi * (sin(drop th) *
             Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + drop v)) /
                 Cx(sqrt(&1 + drop v))) pow m) /
             sqrt(sin(drop th) pow 2 + drop v)) *
                       (sin((&j - &1) * drop th) / sin(drop th)))))`,
      REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `integral (interval[lift(&0),lift pi])
          (\th:real^1. integral (interval[lift(&0),lift V])
            (\v:real^1.
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                 (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
               Cx(&8 * pi * (sin(drop th) *
             Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + drop v)) /
                 Cx(sqrt(&1 + drop v))) pow m) /
             sqrt(sin(drop th) pow 2 + drop v)) *
                  (sin((&j - &1) * drop th) / sin(drop th)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `th:real^1` THEN STRIP_TAC THEN
        MATCH_MP_TAC PAIR_ELLIPTIC_SLICE_FORMULA THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SIN_POS_PI_LE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\x:real^1 v:real^1.
           Cx(&8 * pi * (sin(drop x) *
             Re((complex(cos(drop x),sqrt(sin(drop x) pow 2 + drop v)) /
                 Cx(sqrt(&1 + drop v))) pow m) /
             sqrt(sin(drop x) pow 2 + drop v)) *
              (sin((&j - &1) * drop x) / sin(drop x)))`;
        `\v:real^1.
           f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
             (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))):complex`;
        `lift(&0)`; `lift pi`; `lift(&0)`; `lift V`;
        `&8 * pi * &(j - 1)`] PAIR_FUBINI_BOUNDED_KERNEL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[PAIR_ELLIPTIC_KERNEL_CONTINUOUS] THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; COMPLEX_NORM_CX] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_SUB] THEN
          MATCH_MP_TAC ABS_LE_LEMMA THEN REWRITE_TAC[PI_POS] THEN
          MATCH_MP_TAC PAIR_ELLIPTIC_KERNEL_BOUND THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
          EXISTS_TAC `{v:real^1 | &0 <= drop v}` THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[PAIR_DIAGONAL_PROFILE_CONTINUOUS];
            REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
            MESON_TAC[]]];
        DISCH_THEN ACCEPT_TAC]);;

let PAIR_SPLIT_DIAGONAL_FORMULA =
  let PAIR_REAL_LINE_FOLD = prove
   (`!g:real^1->complex.
       g absolutely_integrable_on {u:real^1 | &0 < drop u} /\
       (\u. g(--u)) absolutely_integrable_on {u:real^1 | &0 < drop u}
       ==> integral (:real^1) g =
           integral {u:real^1 | &0 < drop u} (\u. g u + g(--u))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (--) {u:real^1 | &0 < drop u} = {u:real^1 | drop u <
        &0}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `u:real^1`
         THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[DROP_NEG] THEN ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN EXISTS_TAC `--u:real^1` THEN
        REWRITE_TAC[VECTOR_NEG_NEG; DROP_NEG] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ASSUME `(\u. (g:real^1->complex)(--u)) absolutely_integrable_on
                   {u:real^1 | &0 < drop u}`) THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_REFLECT_GEN] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    ASM_REWRITE_TAC[INTEGRAL_REFLECT_GEN] THEN
    MP_TAC(ISPECL [`g:real^1->complex`; `{u:real^1 | &0 < drop u}`;
                   `{u:real^1 | drop u < &0}`] INTEGRAL_UNION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
      MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY] `(s:real^1->bool) = {} ==> negligible
          s`) THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{vec 0:real^1}` THEN REWRITE_TAC[NEGLIGIBLE_SING] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; IN_UNIV; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `u:real^1` THEN REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN
    REAL_ARITH_TAC) in
  let PAIR_UPPER_PROFILE_CONTINUOUS = prove
   (`!(f:real^2^2->complex) (a1:real) (a2:real) (e:real) (s:real^1->bool).
       smooth_compact_gl2r f /\ ~(a1 * a2 = &0)
       ==> (\u:real^1. f(ring_mat2 a1 (e * drop u) (&0) a2)) continuous_on s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o MATCH_MP PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON o CONJUNCT1)
      ASSUME_TAC) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(\u:real^1. f(ring_mat2 a1 (e * drop u) (&0) a2):complex) =
      (\x:real^4. f(ring_mat2 (x$1) (x$2) (x$3) (x$4))) o
      (\u:real^1. vector[a1; e * drop u; &0; a2]:real^4)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_4]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4; CONTINUOUS_ON_CONST;
                  LIFT_CMUL; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_4; DET_2;
                  RING_MAT2_COMPONENT] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO]]) in
  let PAIR_UPPER_PROFILE_SUPPORT = prove
   (`!(f:real^2^2->complex) (a1:real) (a2:real).
       smooth_compact_gl2r f
       ==> ?X. !c. X <= abs c ==> f(ring_mat2 a1 c (&0) a2) = Cx(&0)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(b:real) + &1` THEN X_GEN_TAC `c:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((vector[a1; c; &0; a2]:real^4) IN k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `norm(vector[a1; c; &0; a2]:real^4) <= b` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `abs((vector[a1; c; &0; a2]:real^4)$2)` THEN
      REWRITE_TAC[COMPONENT_LE_NORM] THEN REWRITE_TAC[VECTOR_4] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[a1; c; &0; a2]:real^4` o
      check (is_neg o lhand o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[VECTOR_4]) in
  let PAIR_SPLIT_INTEGRAND_FORMULA = prove
   (`!(m:num) (f:real^2^2->complex) (a1:real) (a2:real) (u:real) (w:real).
       so2_bi_weight m f /\ &0 < a1 * a2 /\ &0 <= u /\
       (a1 - a2) pow 2 / (&4 * a1 * a2) + inv(&4 * a1 * a2) * u pow 2 = w
       ==> f(ring_mat2 a1 u (&0) a2) + f(ring_mat2 a1 (--u) (&0) a2) =
           Cx(&2 * Re((complex((a1 + a2) / &2,
                               sqrt(a1 * a2) *
                               sqrt(w - (a1 - a2) pow 2 / (&4 * a1 * a2))) /
                       Cx(sqrt(a1 * a2) * sqrt(&1 + w))) pow m)) *
           f(ring_mat2 (sqrt(a1 * a2) * (sqrt(&1 + w) + sqrt w)) (&0) (&0)
                       (sqrt(a1 * a2) * (sqrt(&1 + w) - sqrt w)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((a1:real) = &0) /\ ~(a2 = &0) /\ ~(a1 * a2 = &0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `&0 < (a1:real) * a2` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (w:real)` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_LE_INV_EQ]
            THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 + (w:real) = &0) /\ &0 <= &1 + w` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(complex((a1 + a2) / &2,(u - &0) / &2)) =
      sqrt(a1 * a2) * sqrt(&1 + w) /\
      norm(complex((a1 - a2) / &2,--((u + &0) / &2))) =
      sqrt(a1 * a2) * sqrt w /\
      norm(complex((a1 + a2) / &2,(--u - &0) / &2)) =
      sqrt(a1 * a2) * sqrt(&1 + w) /\
      norm(complex((a1 - a2) / &2,--((--u + &0) / &2))) =
      sqrt(a1 * a2) * sqrt w`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[complex_norm; RE; IM] THEN
      SIMP_TAC[GSYM SQRT_MUL; REAL_LT_IMP_LE; ASSUME `&0 < (a1:real) * a2`;
               ASSUME `&0 <= (w:real)`; ASSUME `&0 <= &1 + (w:real)`] THEN
      REPEAT CONJ_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
      UNDISCH_TAC `~((a1:real) = &0)` THEN UNDISCH_TAC `~((a2:real) = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sqrt(a1 * a2) * sqrt(w - (a1 - a2) pow 2 / (&4 * a1 * a2)) = u / &2`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `w - (a1 - a2) pow 2 / (&4 * a1 * a2) =
                    inv(&4 * a1 * a2) * u pow 2` SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[GSYM SQRT_MUL; REAL_LT_IMP_LE; ASSUME `&0 < (a1:real) * a2`;
               REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LE_POW_2;
               REAL_ARITH `&0 < (x:real) ==> &0 <= &4 * x`] THEN
      MATCH_MP_TAC SQRT_UNIQUE THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~((a1:real) = &0)` THEN UNDISCH_TAC `~((a2:real) = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a1:real`; `u:real`;
                  `&0:real`; `a2:real`] PAIR_WEIGHT_DIAGONAL_FORMULA) THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a1:real`; `--u:real`;
                  `&0:real`; `a2:real`] PAIR_WEIGHT_DIAGONAL_FORMULA) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_NORM_ZERO; REAL_ENTIRE; SQRT_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_SUB_LDISTRIB; REAL_SUB_RZERO] THEN
    SUBGOAL_THEN
     `complex((a1 + a2) / &2,--u / &2) / Cx(sqrt(a1 * a2) * sqrt(&1 + w)) =
      cnj(complex((a1 + a2) / &2,u / &2) / Cx(sqrt(a1 * a2) * sqrt(&1 + w)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CNJ_DIV; CNJ_CX] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE; IM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CNJ_POW; GSYM COMPLEX_ADD_RDISTRIB; COMPLEX_ADD_CNJ]) in
  let PAIR_SPLIT_PROFILE_CONTINUOUS = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (A:real) (c:real).
       smooth_compact_gl2r f /\ &0 < r /\ &0 <= A
       ==> (\w:real^1.
              Cx(&2 * Re((complex(c,r * sqrt(drop w - A)) /
                          Cx(r * sqrt(&1 + drop w))) pow m)) *
              f(ring_mat2 (r * (sqrt(&1 + drop w) + sqrt(drop w))) (&0)
                          (&0) (r * (sqrt(&1 + drop w) - sqrt(drop w)))))
           continuous_on {w:real^1 | A <= drop w}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{w:real^1 | &0 <= drop w}` THEN
      ASM_SIMP_TAC[PAIR_DIAGONAL_PROFILE_CONTINUOUS] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `!(q:real^1->complex) s. q continuous_on s
          ==> (\w. Cx(&2 * Re(q w))) continuous_on s`
    MATCH_MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1 COMPLEX_ADD_CNJ)] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`q:real^1->complex`; `cnj`; `s:real^1->bool`]
        CONTINUOUS_ON_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF; CONTINUOUS_ON_CNJ];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_TRAD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL;
      ALL_TAC;
      REWRITE_TAC[IN_ELIM_THM; CX_INJ; REAL_ENTIRE; SQRT_EQ_0] THEN
      ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
    REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_SUB; LIFT_DROP] THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_SUB; CONTINUOUS_ON_CONST;
             CONTINUOUS_ON_ID]) in
  let PAIR_SPLIT_REDUCTION2 = prove
   (`!(m:num) (f:real^2^2->complex) (a1:real) (a2:real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < a1 * a2
       ==> (\v. Cx(inv(&2 * sqrt(inv(&4 * a1 * a2) *
                           (drop v - (a1 - a2) pow 2 / (&4 * a1 * a2))))) *
                  (Cx(&2 * Re((complex((a1 + a2) / &2,
                                       sqrt(a1 * a2) *
                                       sqrt(drop v - (a1 - a2) pow 2 /
                                                     (&4 * a1 * a2))) /
                               Cx(sqrt(a1 * a2) * sqrt(&1 + drop v))) pow m)) *
                   f(ring_mat2 (sqrt(a1 * a2) *
                                (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                               (sqrt(a1 * a2) *
                                (sqrt(&1 + drop v) - sqrt(drop v))))))
             absolutely_integrable_on
             {v:real^1 | (a1 - a2) pow 2 / (&4 * a1 * a2) < drop v} /\
           split_transform f a1 a2 =
           integral {v:real^1 | (a1 - a2) pow 2 / (&4 * a1 * a2) < drop v}
             (\v. Cx(inv(&2 * sqrt(inv(&4 * a1 * a2) *
                           (drop v - (a1 - a2) pow 2 / (&4 * a1 * a2))))) *
                  (Cx(&2 * Re((complex((a1 + a2) / &2,
                                       sqrt(a1 * a2) *
                                       sqrt(drop v - (a1 - a2) pow 2 /
                                                     (&4 * a1 * a2))) /
                               Cx(sqrt(a1 * a2) * sqrt(&1 + drop v))) pow m)) *
                   f(ring_mat2 (sqrt(a1 * a2) *
                                (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                               (sqrt(a1 * a2) *
                                (sqrt(&1 + drop v) - sqrt(drop v))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a1:real) * a2 = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[split_transform] THEN
    SUBGOAL_THEN
     `!th:real^1. integral (:real^1)
         (\u:real^1. (f:real^2^2->complex)
                      (ring_mat2 (cos(drop th)) (sin(drop th))
                                 (--(sin(drop th))) (cos(drop th)) **
                       ring_mat2 a1 (drop u) (&0) a2 **
                       ring_mat2 (cos(drop th)) (--(sin(drop th)))
                                 (sin(drop th)) (cos(drop th)))) =
         integral (:real^1) (\u. f(ring_mat2 a1 (drop u) (&0) a2))`
    ASSUME_TAC THENL
     [GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `u:real^1` THEN
      FIRST_ASSUM(MP_TAC o SPECL [`drop th`; `--(drop th)`;
        `ring_mat2 a1 (drop u) (&0) a2`] o REWRITE_RULE[so2_bi_weight]) THEN
      REWRITE_TAC[SIN_NEG; COS_NEG; REAL_NEG_NEG; REAL_ADD_RINV;
                  REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID]
                      THEN
      DISCH_THEN(fun t -> REWRITE_TAC[t]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[INTEGRAL_CONST; CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS;
             PI_POS_LE] THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL; REAL_SUB_RZERO]
        THEN
    SIMP_TAC[REAL_FIELD `&0 < p ==> &1 / (&2 * p) * &2 * p = &1`; PI_POS;
             COMPLEX_MUL_LID] THEN
    MP_TAC(SPECL [`f:real^2^2->complex`; `a1:real`; `a2:real`]
      PAIR_UPPER_PROFILE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `X:real`) THEN
    SUBGOAL_THEN
     `!e:real. abs e = &1
          ==> (\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (e * drop u) (&0)
              a2))
              absolutely_integrable_on {u:real^1 | &0 < drop u}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\c:real. (f:real^2^2->complex)(ring_mat2 a1 (e * c) (&0)
          a2)`;
                     `&0:real`; `abs (X:real)`]
                         PAIR_HALFLINE_ABSOLUTELY_INTEGRABLE)
                         THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[PAIR_UPPER_PROFILE_CONTINUOUS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0)
        a2)`
      PAIR_REAL_LINE_FOLD) THEN
    REWRITE_TAC[DROP_NEG] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `&1:real`) THEN
        REWRITE_TAC[REAL_ABS_NUM; REAL_MUL_LID];
        FIRST_X_ASSUM(MP_TAC o SPEC `--(&1):real`) THEN
        REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_NUM; REAL_MUL_LNEG; REAL_MUL_LID]];
      DISCH_THEN SUBST1_TAC] THEN
    ABBREV_TAC
     `H = \w:real.
        Cx(&2 * Re((complex((a1 + a2) / &2,
                            sqrt(a1 * a2) *
                            sqrt(w - (a1 - a2) pow 2 / (&4 * a1 * a2))) /
                    Cx(sqrt(a1 * a2) * sqrt(&1 + w))) pow m)) *
        f(ring_mat2 (sqrt(a1 * a2) * (sqrt(&1 + w) + sqrt w)) (&0) (&0)
                    (sqrt(a1 * a2) * (sqrt(&1 + w) - sqrt w))):complex` THEN
    SUBGOAL_THEN
     `!u:real. &0 <= u
         ==> f(ring_mat2 a1 u (&0) a2) + f(ring_mat2 a1 (--u) (&0) a2) =
             (H:real->complex)((a1 - a2) pow 2 / (&4 * a1 * a2) +
                               inv(&4 * a1 * a2) * u pow 2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "H" THEN
      MATCH_MP_TAC PAIR_SPLIT_INTEGRAND_FORMULA THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral {u:real^1 | &0 < drop u}
        (\u. f(ring_mat2 a1 (drop u) (&0) a2) +
             f(ring_mat2 a1 (--(drop u)) (&0) a2)) =
      integral {u:real^1 | &0 < drop u}
        (\u. (H:real->complex)((a1 - a2) pow 2 / (&4 * a1 * a2) +
                               inv(&4 * a1 * a2) * drop u pow 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:real->complex`; `(a1 - a2) pow 2 / (&4 * a1 * a2)`;
                   `inv(&4 * a1 * a2)`; `&0:real`; `abs (X:real)`]
      PAIR_QUADRATIC_SUBSTITUTION) THEN
    REWRITE_TAC[REAL_ARITH `a + (b:real) * &0 pow 2 = a`; REAL_LE_REFL] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
        EXPAND_TAC "H" THEN MATCH_MP_TAC PAIR_SPLIT_PROFILE_CONTINUOUS THEN
        ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC REAL_LE_DIV THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        MP_TAC(SPEC `x:real` (ASSUME
         `!u:real. &0 <= u
            ==> f(ring_mat2 a1 u (&0) a2) + f(ring_mat2 a1 (--u) (&0) a2) =
                (H:real->complex)((a1 - a2) pow 2 / (&4 * a1 * a2) +
                                  inv(&4 * a1 * a2) * u pow 2)`)) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        SUBGOAL_THEN `(X:real) <= abs x /\ X <= abs(--x)` STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[REAL_ABS_NEG] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[COMPLEX_ADD_LID]];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)] THEN
                           MP_TAC(CONJUNCT1 th)) THEN
      EXPAND_TAC "H" THEN REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL]]) in
  prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (t:real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r
       ==> (\v:real^1.
              Cx(r / sqrt(drop v - ((exp t - exp(--t)) / &2) pow 2)) *
              (Cx(&2 * Re((complex((exp t + exp(--t)) / &2,
                                   sqrt(drop v - ((exp t - exp(--t)) / &2) pow
                                       2)) /
                           Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                           (r * (sqrt(&1 + drop v) - sqrt(drop v))))))
           absolutely_integrable_on
           {v:real^1 | ((exp t - exp(--t)) / &2) pow 2 < drop v} /\
           split_transform f (r * exp t) (r * exp(--t)) =
           integral {v:real^1 | ((exp t - exp(--t)) / &2) pow 2 < drop v}
            (\v:real^1.
              Cx(r / sqrt(drop v - ((exp t - exp(--t)) / &2) pow 2)) *
              (Cx(&2 * Re((complex((exp t + exp(--t)) / &2,
                                   sqrt(drop v - ((exp t - exp(--t)) / &2) pow
                                       2)) /
                           Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                           (r * (sqrt(&1 + drop v) - sqrt(drop v)))))) /\
           split_transform f (--(r * exp t)) (--(r * exp(--t))) =
           Cx(--(&1) pow m) *
           integral {v:real^1 | ((exp t - exp(--t)) / &2) pow 2 < drop v}
            (\v:real^1.
              Cx(r / sqrt(drop v - ((exp t - exp(--t)) / &2) pow 2)) *
              (Cx(&2 * Re((complex((exp t + exp(--t)) / &2,
                                   sqrt(drop v - ((exp t - exp(--t)) / &2) pow
                                       2)) /
                           Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                           (r * (sqrt(&1 + drop v) - sqrt(drop v))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(r * exp t) * (r * exp(--t)) = r pow 2 /\
      (--(r * exp t)) * (--(r * exp(--t))) = r pow 2`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
      MP_TAC(SPEC `t:real` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r * exp t - r * exp(--t)) pow 2 / (&4 * r pow 2) =
      ((exp t - exp(--t)) / &2) pow 2 /\
      (--(r * exp t) - --(r * exp(--t))) pow 2 / (&4 * r pow 2) =
      ((exp t - exp(--t)) / &2) pow 2 /\
      (r * exp t + r * exp(--t)) / &2 = r * ((exp t + exp(--t)) / &2) /\
      (--(r * exp t) + --(r * exp(--t))) / &2 =
      --(r * ((exp t + exp(--t)) / &2))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. inv(&2 * sqrt(inv(&4 * r pow 2) * x)) = r / sqrt x`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SQRT_MUL; SQRT_INV] THEN
      ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
       [MATCH_MP_TAC(MESON[POW_2_SQRT]
          `x = y pow 2 /\ &0 <= y ==> sqrt x = y`) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `sqrt x = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_INV_0; real_div];
        UNDISCH_TAC `~(sqrt x = &0)` THEN UNDISCH_TAC `&0 < (r:real)` THEN
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c s q. complex(r * c,r * s) / Cx(r * q) = complex(c,s) / Cx q`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_TRAD; CX_MUL; complex_div;
                                      COMPLEX_INV_MUL] THEN
      SUBGOAL_THEN `Cx r * inv(Cx r) = Cx(&1)` MP_TAC THENL
       [MATCH_MP_TAC COMPLEX_MUL_RINV THEN
        REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c s q. Re((complex(--(r * c),r * s) / Cx(r * q)) pow m) =
              --(&1) pow m * Re((complex(c,s) / Cx q) pow m)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_MUL_RNEG] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `complex(--c,s) / Cx q = --Cx(&1) * cnj(complex(c,s) / Cx q)`
      SUBST1_TAC THENL
       [REWRITE_TAC[CNJ_DIV; COMPLEX_TRAD; CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX;
                    complex_div; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[COMPLEX_POW_MUL; GSYM CNJ_POW; GSYM CX_NEG; GSYM CX_POW;
                    RE_MUL_CX; RE_CNJ]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r * exp t`;
                  `r * exp(--t)`] PAIR_SPLIT_REDUCTION2) THEN
    ASM_SIMP_TAC[REAL_POW_LT; POW_2_SQRT; REAL_LT_IMP_LE] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `--(r * exp t)`;
                  `--(r * exp(--t))`] PAIR_SPLIT_REDUCTION2) THEN
    ASM_SIMP_TAC[REAL_POW_LT; POW_2_SQRT; REAL_LT_IMP_LE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let PAIR_SPLIT_PARITY_SUM = prove
 (`!(m:num) (f:real^2^2->complex) (r:real) (t:real) (j:num).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r
     ==> split_transform f (r * exp t) (r * exp(--t)) +
         --Cx(&1) pow j *
         split_transform f (--(r * exp t)) (--(r * exp(--t))) =
         Cx(&1 + --(&1) pow (j + m)) *
         integral {v:real^1 | ((exp t - exp(--t)) / &2) pow 2 < drop v}
          (\v:real^1.
            Cx(r / sqrt(drop v - ((exp t - exp(--t)) / &2) pow 2)) *
            (Cx(&2 * Re((complex((exp t + exp(--t)) / &2,
                                 sqrt(drop v - ((exp t - exp(--t)) / &2) pow 2))
                                     /
                         Cx(sqrt(&1 + drop v))) pow m)) *
             f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `t:real`]
    PAIR_SPLIT_DIAGONAL_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_ADD; COMPLEX_POW_ADD; CX_ADD; CX_MUL; CX_POW; CX_NEG;
              COMPLEX_ADD_RDISTRIB; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC]);;

let PAIR_ELLIPTIC_SLICE_INTEGRABLE =
  let ABS_LE_LEMMA = prove
   (`!(p:real) (z:real) (n:real).
        &0 < p /\ abs z <= n ==> abs(&8 * p * z) <= &8 * p * n`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; ARITH;
                 REAL_ARITH `&0 < (p:real) ==> abs p = p`]) in
  prove
   (`!(m:num) (j:num) (v:real) (w:complex).
       1 <= j /\ &0 < v
       ==> (\th:real^1. w *
              Cx(&8 * pi * (sin(drop th) *
                 Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + v)) /
                     Cx(sqrt(&1 + v))) pow m) /
                 sqrt(sin(drop th) pow 2 + v)) *
                 (sin((&j - &1) * drop th) / sin(drop th))))
           absolutely_integrable_on interval[lift(&0),lift pi]`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `(\th:real^1. lift(&8 * pi * &(j - 1)))` THEN
    REWRITE_TAC[INTEGRABLE_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE_SET) THEN
      EXISTS_TAC `interval(lift(&0),lift pi)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
        EXISTS_TAC `interval[lift(&0),lift pi] DIFF interval(lift(&0),lift pi)`
            THEN
        REWRITE_TAC[NEGLIGIBLE_FRONTIER_INTERVAL] THEN
        MP_TAC(ISPECL [`lift(&0)`; `lift pi`] INTERVAL_OPEN_SUBSET_CLOSED) THEN
        SET_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_INTERVAL] THEN
      SUBGOAL_THEN
       `(\th:real^1.
           Cx(&8 * pi * (sin(drop th) *
              Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + v)) /
                  Cx(sqrt(&1 + v))) pow m) /
              sqrt(sin(drop th) pow 2 + v)) *
              (sin((&j - &1) * drop th) / sin(drop th)))) =
        (\p:real^(1,1)finite_sum.
          Cx(&8 * pi *
             (sin(drop(fstcart p)) *
              Re((complex(cos(drop(fstcart p)),
                          sqrt(sin(drop(fstcart p)) pow 2 +
                               drop(sndcart p))) /
                  Cx(sqrt(&1 + drop(sndcart p)))) pow m) /
              sqrt(sin(drop(fstcart p)) pow 2 + drop(sndcart p))) *
             (sin((&j - &1) * drop(fstcart p)) / sin(drop(fstcart p))))) o
        (\th:real^1. pastecart th (lift v))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                    LIFT_DROP];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval(lift(&0),lift pi) PCROSS
                    interval(lift(&0),lift(v + &1))` THEN
        REWRITE_TAC[PAIR_ELLIPTIC_KERNEL_CONTINUOUS] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS;
                    IN_INTERVAL_1; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; COMPLEX_NORM_CX] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_SUB] THEN
      MATCH_MP_TAC ABS_LE_LEMMA THEN REWRITE_TAC[PI_POS] THEN
      MATCH_MP_TAC PAIR_ELLIPTIC_KERNEL_BOUND THEN ASM_REAL_ARITH_TAC]);;

let PAIR_ELLIPTIC_SLICE_ODD_ZERO =
  let PAIR_ELLIPTIC_KERNEL_REFLECT = prove
   (`!(m:num) (j:num) (th:real) (v:real).
       1 <= j
       ==> (sin(pi - th) *
            Re((complex(cos(pi - th),sqrt(sin(pi - th) pow 2 + v)) /
                Cx(sqrt(&1 + v))) pow m) /
            sqrt(sin(pi - th) pow 2 + v)) *
           (sin((&j - &1) * (pi - th)) / sin(pi - th)) =
           --(&1) pow (j + m) *
           (sin th *
            Re((complex(cos th,sqrt(sin th pow 2 + v)) /
                Cx(sqrt(&1 + v))) pow m) /
            sqrt(sin th pow 2 + v)) *
           (sin((&j - &1) * th) / sin th)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?n. j = n + 1` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
     [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `((n:real) + &1) - &1 = n`]
        THEN
    SUBGOAL_THEN `sin(pi - th) = sin th /\ cos(pi - th) = --cos th`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[SIN_SUB; COS_SUB; SIN_PI; COS_PI] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sin(&n * (pi - th)) = --(&1) pow n * --sin(&n * th)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_SUB_LDISTRIB; SIN_SUB; SIN_NPI; COS_NPI] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c s q. Re((complex(--c,s) / Cx q) pow m) =
              --(&1) pow m * Re((complex(c,s) / Cx q) pow m)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `complex(--c,s) / Cx q = --Cx(&1) * cnj(complex(c,s) / Cx q)`
      SUBST1_TAC THENL
       [REWRITE_TAC[CNJ_DIV; COMPLEX_TRAD; CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX;
                    complex_div; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[COMPLEX_POW_MUL; GSYM CNJ_POW; GSYM CX_NEG; GSYM CX_POW;
                    RE_MUL_CX; RE_CNJ]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    ABBREV_TAC `(a:real) = --(&1) pow n` THEN ABBREV_TAC `(b:real) = --(&1) pow
        m` THEN
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING) in
  prove
   (`!(m:num) (j:num) (v:real) (w:complex).
       1 <= j /\ ~EVEN(j + m) /\ &0 < v
       ==> integral (interval[lift(&0),lift pi])
             (\th:real^1. w *
                Cx(&8 * pi * (sin(drop th) *
                   Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + v)) /
                       Cx(sqrt(&1 + v))) pow m) /
                   sqrt(sin(drop th) pow 2 + v)) *
                   (sin((&j - &1) * drop th) / sin(drop th)))) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:real^1->complex.
        integral (interval[lift(&0),lift pi]) (\x. g(lift pi - x)) =
        integral (interval[lift(&0),lift pi]) g`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`\y:real^1. (g:real^1->complex)(lift pi + y)`;
                     `--lift pi`; `lift(&0)`] INTEGRAL_REFLECT) THEN
      MP_TAC(ISPECL [`g:real^1->complex`; `interval[--lift pi,lift(&0)]`;
                     `lift pi`] INTEGRAL_TRANSLATION) THEN
      REWRITE_TAC[GSYM(CONJUNCT1 INTERVAL_TRANSLATION)] THEN
      REWRITE_TAC[GSYM LIFT_NEG; GSYM LIFT_ADD; REAL_NEG_0; REAL_NEG_NEG;
                  VECTOR_NEG_NEG; REAL_ADD_RINV; REAL_ADD_RID] THEN
      REWRITE_TAC[GSYM VECTOR_SUB] THEN
      DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `g = \th:real^1. w *
            Cx(&8 * pi * (sin(drop th) *
               Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + v)) /
                   Cx(sqrt(&1 + v))) pow m) /
               sqrt(sin(drop th) pow 2 + v)) *
               (sin((&j - &1) * drop th) / sin(drop th)))` THEN
    SUBGOAL_THEN `!x:real^1. g(lift pi - x) = --((g:real^1->complex) x)`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN
      ASM_SIMP_TAC[PAIR_ELLIPTIC_KERNEL_REFLECT; REAL_POW_NEG; REAL_POW_ONE]
          THEN
      REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_MUL_LID; CX_NEG;
                  COMPLEX_MUL_RNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (interval[lift(&0),lift pi]) (g:real^1->complex) =
      --integral (interval[lift(&0),lift pi]) g`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `integral (interval[lift(&0),lift pi])
          (\x. (g:real^1->complex)(lift pi - x))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
        REWRITE_TAC[ASSUME `!x:real^1. g(lift pi - x) = --((g:real^1->complex)
            x)`] THEN
        MATCH_MP_TAC INTEGRAL_NEG THEN EXPAND_TAC "g" THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC PAIR_ELLIPTIC_SLICE_INTEGRABLE THEN ASM_REWRITE_TAC[]];
      CONV_TAC COMPLEX_RING]);;

let PAIR_SPLIT_KERNEL_ABS_INTEGRABLE =
  let PAIR_SPLIT_KERNEL_CONTINUOUS =
    let CX_RC = prove
     (`!(g:real^(1,1)finite_sum->real) a.
         g real_continuous (at a) ==> (\p. Cx(g p)) continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
    and RC_COMP = prove
     (`!(h:real->real) (g:real^(1,1)finite_sum->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^(1,1)finite_sum. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and RE_RC = prove
     (`!(q:real^(1,1)finite_sum->complex) a.
         q continuous (at a) ==> (\p. Re(q p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^(1,1)finite_sum. Re(q p)) = Re o q`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
                   REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
    and DROPF_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(fstcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART])
    and DROPS_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(sndcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART])
    and PHI_AT = prove
     (`!(f:real^2^2->complex) r (y:real^1).
         smooth_compact_gl2r f /\ &0 < r /\ &0 < drop y
         ==> (\v:real^1. f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                           (&0) (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v)))))
             continuous (at y)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`\v:real^1. (f:real^2^2->complex)
           (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                      (&0) (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v))))`;
        `{v:real^1 | &0 < drop v}`] CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `{v:real^1 | &0 <= drop v}` THEN
        ASM_SIMP_TAC[PAIR_DIAGONAL_PROFILE_CONTINUOUS] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
         smooth_compact_gl2r f /\ &0 < r /\
         (!x. (K:real->real) real_continuous (atreal x))
         ==> (\p:real^(1,1)finite_sum.
                Cx(K(abs(drop(fstcart p)))) *
                (Cx(r / sqrt(drop(sndcart p) - ((exp(drop(fstcart p)) -
                    exp(--(drop(fstcart p)))) / &2) pow 2)) *
                 (Cx(&2 * Re((complex((exp(drop(fstcart p)) +
                     exp(--(drop(fstcart p)))) / &2,
                                      sqrt(drop(sndcart p) - ((exp(drop(fstcart
                                          p)) - exp(--(drop(fstcart p)))) / &2)
                                              pow 2)) /
                              Cx(sqrt(&1 + drop(sndcart p)))) pow m)) *
                  (f:real^2^2->complex)(ring_mat2 (r * (sqrt(&1 + drop(sndcart
                      p)) + sqrt(drop(sndcart p)))) (&0) (&0)
                          (r * (sqrt(&1 + drop(sndcart p)) - sqrt(drop(sndcart
                              p))))))))
             continuous_on {p | ((exp(drop(fstcart p)) - exp(--(drop(fstcart
                 p)))) / &2) pow 2 < drop(sndcart p)}`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!p:real^(1,1)finite_sum. &0 < drop(sndcart p)
          ==> (\p. (f:real^2^2->complex)(ring_mat2 (r * (sqrt(&1 + drop(sndcart
              p)) + sqrt(drop(sndcart p)))) (&0) (&0)
                          (r * (sqrt(&1 + drop(sndcart p)) - sqrt(drop(sndcart
                              p)))))) continuous (at p)`
      ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(\p:real^(1,1)finite_sum. (f:real^2^2->complex)(ring_mat2 (r *
             (sqrt(&1 + drop(sndcart p)) + sqrt(drop(sndcart p)))) (&0) (&0)
                          (r * (sqrt(&1 + drop(sndcart p)) - sqrt(drop(sndcart
                              p)))))) =
          (\v:real^1. (f:real^2^2->complex)(ring_mat2 (r * (sqrt(&1 + drop v) +
              sqrt(drop v)))
                         (&0) (&0) (r * (sqrt(&1 + drop v) - sqrt(drop v))))) o
          sndcart`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
        SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART] THEN
        MATCH_MP_TAC PHI_AT THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      REWRITE_TAC[FORALL_PASTECART; IN_ELIM_THM; FSTCART_PASTECART;
                  SNDCART_PASTECART] THEN
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < drop y` ASSUME_TAC THENL
       [MP_TAC(SPEC `(exp(drop x) - exp(--(drop x))) / &2` REAL_LE_POW_2) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_TRAD] THEN
      REPEAT(FIRST
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
          REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REWRITE_TAC[] THEN NO_TAC);
        MATCH_MP_TAC CX_RC;
        MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC DROPF_RC; MATCH_ACCEPT_TAC DROPS_RC;
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_NEG;
        MATCH_MP_TAC REAL_CONTINUOUS_ABS;
        MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_POW;
        MATCH_MP_TAC RE_RC;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
        MATCH_MP_TAC RC_COMP THEN CONJ_TAC THENL
         [FIRST(FIRST_ASSUM MATCH_ACCEPT_TAC :: map MATCH_ACCEPT_TAC
             [REAL_CONTINUOUS_AT_EXP;
            REAL_CONTINUOUS_AT_SQRT]);
          ALL_TAC]]) THEN
      REWRITE_TAC[NETLIMIT_AT; FSTCART_PASTECART; SNDCART_PASTECART; CX_INJ;
                  SQRT_EQ_0] THEN
      ASM_REAL_ARITH_TAC) in
  let PAIR_SPLIT_KERNEL_MEASURABLE =
    let RC_COMP = prove
     (`!(h:real->real) (g:real^(1,1)finite_sum->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^(1,1)finite_sum. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and DROPF_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(fstcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART])
    and DROPS_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(sndcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
         smooth_compact_gl2r f /\ &0 < r /\
         (!x. (K:real->real) real_continuous (atreal x))
         ==> (\q. if q IN {p | ((exp(drop(fstcart p)) - exp(--(drop(fstcart
             p)))) / &2) pow 2 < drop(sndcart p)}
                  then (\p:real^(1,1)finite_sum.
                Cx(K(abs(drop(fstcart p)))) *
                (Cx(r / sqrt(drop(sndcart p) - ((exp(drop(fstcart p)) -
                    exp(--(drop(fstcart p)))) / &2) pow 2)) *
                 (Cx(&2 * Re((complex((exp(drop(fstcart p)) +
                     exp(--(drop(fstcart p)))) / &2,
                                      sqrt(drop(sndcart p) - ((exp(drop(fstcart
                                          p)) - exp(--(drop(fstcart p)))) / &2)
                                              pow 2)) /
                              Cx(sqrt(&1 + drop(sndcart p)))) pow m)) *
                  (f:real^2^2->complex)(ring_mat2 (r * (sqrt(&1 + drop(sndcart
                      p)) + sqrt(drop(sndcart p)))) (&0) (&0)
                          (r * (sqrt(&1 + drop(sndcart p)) - sqrt(drop(sndcart
                              p)))))))) q else vec 0)
             measurable_on (:real^(1,1)finite_sum)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURABLE_ON_UNIV; ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      ASM_SIMP_TAC[PAIR_SPLIT_KERNEL_CONTINUOUS] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      MP_TAC(ISPECL
       [`\p:real^(1,1)finite_sum. lift(drop(sndcart p) - ((exp(drop(fstcart p))
           - exp(--(drop(fstcart p)))) / &2) pow 2)`;
        `{x:real^1 | x$1 > &0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; GSYM drop;
                  LIFT_DROP; real_gt; REAL_SUB_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:real^(1,1)finite_sum` THEN
      REWRITE_TAC[GSYM(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_CONTINUOUS1)] THEN
      REPEAT(FIRST
       [MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC DROPF_RC; MATCH_ACCEPT_TAC DROPS_RC;
        MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_NEG;
        MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_POW;
        MATCH_MP_TAC RC_COMP THEN CONJ_TAC THENL
         [FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; MATCH_ACCEPT_TAC
             REAL_CONTINUOUS_AT_EXP]; ALL_TAC]]) THEN
      REWRITE_TAC[NETLIMIT_AT] THEN REAL_ARITH_TAC) in
  let PAIR_INV_SQRT_HAS_INTEGRAL = prove
   (`!a b. a < b
           ==> ((\y:real^1. lift(inv(sqrt(drop y - a)))) has_integral
                lift(&2 * sqrt(b - a))) (interval(lift a,lift b))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_INTEGRAL_OPEN_INTERVAL] THEN
    MP_TAC(ISPECL [`\x:real. &2 * sqrt(x - a)`; `\x:real. inv(sqrt(x - a))`;
                   `a:real`; `b:real`]
      REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
    REWRITE_TAC[REAL_SUB_REFL; SQRT_0; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        SUBGOAL_THEN `(\x:real. sqrt(x - a)) = sqrt o (\x. x - a)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC[REAL_CONTINUOUS_ON_SQRT; REAL_CONTINUOUS_ON_SUB;
                 REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST];
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        REAL_DIFF_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
        REWRITE_TAC[REAL_INV_MUL] THEN REAL_ARITH_TAC];
      REWRITE_TAC[HAS_REAL_INTEGRAL; o_DEF; LIFT_DROP]]) in
  let PAIR_SPLIT_MAJORANT_SLICE = prove
   (`!(K:real) (V:real) (a:real).
       ((\y:real^1. if a < drop y /\ drop y < V
                    then lift(K * inv(sqrt(drop y - a))) else vec 0)
        has_integral lift(K * &2 * sqrt(max (V - a) (&0)))) (:real^1)`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `a:real < V` THENL
     [SUBGOAL_THEN `max ((V:real) - a) (&0) = V - a` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `!y:real^1. (a < drop y /\ drop y < V) <=> y IN interval(lift a,lift V)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP]; ALL_TAC] THEN
      REWRITE_TAC[HAS_INTEGRAL_RESTRICT_UNIV] THEN
      ONCE_REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
      ASM_SIMP_TAC[PAIR_INV_SQRT_HAS_INTEGRAL];
      SUBGOAL_THEN `max ((V:real) - a) (&0) = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SQRT_0; REAL_MUL_RZERO; LIFT_NUM] THEN
      SUBGOAL_THEN `!y:real^1. ~(a < drop y /\ drop y < V)`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[HAS_INTEGRAL_0]]]) in
  let PAIR_SPLIT_MAJORANT_PROFILE_INTEGRABLE =
    let SINH_LOWER = prove
     (`!t. (t / &2) pow 2 <= ((exp t - exp(--t)) / &2) pow 2`,
      GEN_TAC THEN REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
      MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `--(t:real)` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`t:real`; `&0:real`] REAL_EXP_MONO_LE) THEN
      MP_TAC(SPECL [`--(t:real)`; `&0:real`] REAL_EXP_MONO_LE) THEN
      REWRITE_TAC[REAL_EXP_0] THEN REAL_ARITH_TAC)
    and RC1_COMP = prove
     (`!(h:real->real) (g:real^1->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and DROP_RC = prove
     (`!a:real^1. (\p. drop p) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
                  CONTINUOUS_AT_ID]) in
    prove
     (`!(K:real) (V:real).
         &0 <= V
         ==> (\x:real^1. lift(K * &2 *
                sqrt(max (V - ((exp(drop x) - exp(--(drop x))) / &2) pow 2)
                         (&0))))
             integrable_on (:real^1)`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
      EXISTS_TAC `interval[lift(--(&2 * (V + &1))),lift(&2 * (V + &1))]` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN
         `max (V - ((exp(drop x) - exp(--(drop x))) / &2) pow 2) (&0) = &0`
        SUBST1_TAC THENL
         [MP_TAC(SPEC `drop x` SINH_LOWER) THEN
          SUBGOAL_THEN `(V + &1) pow 2 <= (drop x / &2) pow 2` MP_TAC THENL
           [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
            ALL_TAC] THEN
          MP_TAC(SPECL [`V:real`; `(V:real) + &1`] REAL_LE_MUL) THEN
          REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[SQRT_0; REAL_MUL_RZERO; LIFT_NUM]];
        MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
        X_GEN_TAC `a:real^1` THEN DISCH_THEN(K ALL_TAC) THEN
        REWRITE_TAC[GSYM(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_CONTINUOUS1)] THEN
        REPEAT(FIRST
         [MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
          MATCH_ACCEPT_TAC DROP_RC;
          MATCH_ACCEPT_TAC (REWRITE_RULE[ETA_AX] DROP_RC);
          MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_NEG;
          MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_POW;
          MATCH_MP_TAC RC1_COMP THEN CONJ_TAC THENL
           [FIRST(map MATCH_ACCEPT_TAC [REAL_CONTINUOUS_AT_EXP;
              REAL_CONTINUOUS_AT_SQRT]);
            ALL_TAC]]) THEN
        REWRITE_TAC[NETLIMIT_AT] THEN REAL_ARITH_TAC]) in
  let PAIR_SPLIT_MAJORANT_INTEGRABLE =
    let RC_COMP = prove
     (`!(h:real->real) (g:real^(1,1)finite_sum->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^(1,1)finite_sum. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and DROPF_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(fstcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART])
    and DROPS_RC = prove
     (`!a:real^(1,1)finite_sum. (\p. drop(sndcart p)) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART])
    and NEG_LEMMA = prove
     (`!P:real^1->bool. (!x. P x) ==> negligible {x | ~P x}`,
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EMPTY_GSPEC; NEGLIGIBLE_EMPTY])
    and NORM_LEMMA = prove
     (`!(K:real) (a:real) (b:real) (y:real^1).
         &0 <= K
         ==> lift(norm(if a < drop y /\ drop y < b
                       then lift(K * inv(sqrt(drop y - a))) else vec 0)) =
             (if a < drop y /\ drop y < b
              then lift(K * inv(sqrt(drop y - a))) else vec 0)`,
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[NORM_0; LIFT_NUM; NORM_LIFT] THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC) in
    let RC_LOOP =
      REWRITE_TAC[GSYM(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_CONTINUOUS1)] THEN
      REPEAT(FIRST
       [MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC DROPF_RC; MATCH_ACCEPT_TAC DROPS_RC;
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_NEG;
        MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_INV THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_POW;
        MATCH_MP_TAC RC_COMP THEN CONJ_TAC THENL
         [FIRST(map MATCH_ACCEPT_TAC [REAL_CONTINUOUS_AT_EXP;
            REAL_CONTINUOUS_AT_SQRT]);
          ALL_TAC]]) THEN
      REWRITE_TAC[NETLIMIT_AT; SQRT_EQ_0] THEN ASM_REAL_ARITH_TAC in
    prove
     (`!(K:real) (V:real).
         &0 <= K /\ &0 <= V
         ==> (\q. if q IN {p:real^(1,1)finite_sum |
                       ((exp(drop(fstcart p)) - exp(--(drop(fstcart p)))) / &2)
                       pow 2 < drop(sndcart p) /\ drop(sndcart p) < V}
                  then lift(K * inv(sqrt(drop(sndcart q) -
                         ((exp(drop(fstcart q)) - exp(--(drop(fstcart q)))) /
                             &2)
                         pow 2)))
                  else vec 0)
             integrable_on (:real^(1,1)finite_sum)`,
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FUBINI_TONELLI o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
          X_GEN_TAC `x:real^(1,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN
          STRIP_TAC THEN RC_LOOP;
          MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
          MP_TAC(ISPECL
           [`\p:real^(1,1)finite_sum. lift(min (drop(sndcart p) -
               ((exp(drop(fstcart p)) - exp(--(drop(fstcart p)))) / &2) pow 2)
               (V - drop(sndcart p)))`;
            `{x:real^1 | x$1 > &0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
          REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; GSYM drop;
                      LIFT_DROP; real_gt; REAL_LT_MIN; REAL_SUB_LT] THEN
          DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:real^(1,1)finite_sum` THEN
          RC_LOOP];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
      ASM_SIMP_TAC[NORM_LEMMA] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NEG_LEMMA THEN X_GEN_TAC `x:real^1` THEN
        MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN CONJ_TAC THENL
         [REWRITE_TAC[DIMINDEX_1; IN_UNIV;
                      ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`] THEN
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM drop] THEN
          COND_CASES_TAC THEN REWRITE_TAC[DROP_VEC; LIFT_DROP; REAL_LE_REFL]
              THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC SQRT_POS_LE THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[integrable_on] THEN EXISTS_TAC
           `lift(K * &2 * sqrt(max (V - ((exp(drop x) - exp(--(drop x))) / &2)
                                   pow 2) (&0)))` THEN
          REWRITE_TAC[PAIR_SPLIT_MAJORANT_SLICE]];
        REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE (SPEC_ALL
            PAIR_SPLIT_MAJORANT_SLICE)] THEN
        ASM_SIMP_TAC[PAIR_SPLIT_MAJORANT_PROFILE_INTEGRABLE]]) in
  let PAIR_DIAGONAL_PROFILE_BOUNDED = prove
   (`!(f:real^2^2->complex) (r:real).
       smooth_compact_gl2r f /\ &0 < r
       ==> ?B. &0 < B /\
               !v. &0 <= v
                   ==> norm(f(ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                                        (r * (sqrt(&1 + v) - sqrt v)))) <= B`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
      PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V0:real`) THEN
    MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
      PAIR_DIAGONAL_PROFILE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\v:real^1. (f:real^2^2->complex)
         (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                    (r * (sqrt(&1 + drop v) - sqrt(drop v))))`;
      `interval[lift(&0),lift(max V0 (&0))]`] COMPACT_CONTINUOUS_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPACT_INTERVAL] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
      GEN_TAC THEN REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED)] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `V0:real <= v` THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE];
      FIRST_X_ASSUM(MP_TAC o SPEC `lift v`) THEN REWRITE_TAC[LIFT_DROP] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC]) in
  let PAIR_KERNEL_REGION_BOUND = prove
   (`!(K:real->real) (V:real).
       (!x. K real_continuous (atreal x))
       ==> ?BK. &0 < BK /\
                !t. ((exp t - exp(--t)) / &2) pow 2 < V ==> abs(K(abs t)) <=
                    BK`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`K:real->real`; `real_interval[&0,&2 * sqrt(abs V)]`]
      REAL_COMPACT_CONTINUOUS_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_COMPACT_INTERVAL;
         REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `abs t <= abs(exp t - exp(--t))` ASSUME_TAC THENL
     [MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `--t:real` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`--t:real`; `&0:real`] REAL_EXP_MONO_LE) THEN
      MP_TAC(SPECL [`t:real`; `&0:real`] REAL_EXP_MONO_LE) THEN
      REWRITE_TAC[REAL_EXP_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((exp t - exp(--t)) / &2) <= sqrt(abs V)` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM POW_2_SQRT_ABS] THEN MATCH_MP_TAC
         SQRT_MONO_LE THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `abs t <= abs(exp t - exp(--t))` THEN REAL_ARITH_TAC]) in
    let NORM_P = prove
     (`!t v. ((exp t - exp(--t)) / &2) pow 2 < v
             ==> norm(complex((exp t + exp(--t)) / &2,
                              sqrt(v - ((exp t - exp(--t)) / &2) pow 2)) /
                      Cx(sqrt(&1 + v))) = &1`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[complex_norm; RE; IM] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_SUB_LE; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN
       `((exp t + exp(--t)) / &2) pow 2 +
        (v - ((exp t - exp(--t)) / &2) pow 2) = &1 + v`
      SUBST1_TAC THENL
       [MP_TAC(SPEC `t:real` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < sqrt(&1 + v)` ASSUME_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN
        MP_TAC(SPEC `(exp t - exp(--t)) / &2` REAL_LE_POW_2) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_DIV_REFL;
                     REAL_LT_IMP_NZ]])
    and RE_POW_LE = prove
     (`!z:complex m. norm z = &1 ==> abs(Re(z pow m)) <= &1`,
      REPEAT STRIP_TAC THEN MP_TAC(SPEC `(z:complex) pow m`
          COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_POW; REAL_POW_ONE] THEN REAL_ARITH_TAC)
    and BOUND4 = prove
     (`!e r s p n B C. abs e <= C /\ &0 <= r /\ &0 <= s /\ abs p <= &2 /\
                     n <= B /\ &0 <= n
                     ==> abs e * (abs(r / s) * (abs p * n)) <=
                         (&2 * r * (B * C)) * inv s`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV;
                   REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
      TRANS_TAC REAL_LE_TRANS `C * ((r * inv s) * (&2 * B))` THEN
      REWRITE_TAC[REAL_ARITH `C * ((r * inv s) * (&2 * B)) <=
                              (&2 * r * (B * C)) * inv s`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL; REAL_LE_INV] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
         smooth_compact_gl2r f /\ &0 < r /\
         (!x. (K:real->real) real_continuous (atreal x))
         ==> (\q. if q IN {p | ((exp(drop(fstcart p)) - exp(--(drop(fstcart
             p)))) / &2) pow 2 < drop(sndcart p)}
                  then (\p:real^(1,1)finite_sum.
                Cx(K(abs(drop(fstcart p)))) *
                (Cx(r / sqrt(drop(sndcart p) - ((exp(drop(fstcart p)) -
                    exp(--(drop(fstcart p)))) / &2) pow 2)) *
                 (Cx(&2 * Re((complex((exp(drop(fstcart p)) +
                     exp(--(drop(fstcart p)))) / &2,
                                      sqrt(drop(sndcart p) - ((exp(drop(fstcart
                                          p)) - exp(--(drop(fstcart p)))) / &2)
                                              pow 2)) /
                              Cx(sqrt(&1 + drop(sndcart p)))) pow m)) *
                  (f:real^2^2->complex)(ring_mat2 (r * (sqrt(&1 + drop(sndcart
                      p)) + sqrt(drop(sndcart p)))) (&0) (&0)
                          (r * (sqrt(&1 + drop(sndcart p)) - sqrt(drop(sndcart
                              p)))))))) q else vec 0)
             absolutely_integrable_on (:real^(1,1)finite_sum)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
        PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V0:real`) THEN
      MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
        PAIR_DIAGONAL_PROFILE_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)
          THEN
      MP_TAC(SPECL [`K:real->real`; `max (V0:real) (&0)`]
          PAIR_KERNEL_REGION_BOUND)
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `BK:real`
          STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE
          THEN
      EXISTS_TAC
       `\q. if q IN {p:real^(1,1)finite_sum |
                  ((exp(drop(fstcart p)) - exp(--(drop(fstcart p)))) / &2)
                  pow 2 < drop(sndcart p) /\ drop(sndcart p) < max V0 (&0)}
            then lift((&2 * r * (B * BK)) * inv(sqrt(drop(sndcart q) -
                ((exp(drop(fstcart q)) - exp(--(drop(fstcart q)))) / &2) pow
                    2)))
            else vec 0` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
          PAIR_SPLIT_KERNEL_MEASURABLE) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PAIR_SPLIT_MAJORANT_INTEGRABLE THEN
        MP_TAC(SPECL [`r:real`; `(B:real) * (BK:real)`] REAL_LT_MUL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `q:real^(1,1)finite_sum` THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `((exp(drop(fstcart q)) - exp(--(drop(fstcart q)))) / &2)
          pow 2 < drop(sndcart(q:real^(1,1)finite_sum))` THEN
      ASM_REWRITE_TAC[NORM_0; DROP_VEC; REAL_LE_REFL] THEN
      SUBGOAL_THEN `&0 <= ((exp(drop(fstcart(q:real^(1,1)finite_sum))) -
          exp(--(drop(fstcart q)))) / &2) pow 2` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
      ASM_CASES_TAC `drop(sndcart(q:real^(1,1)finite_sum)) < max V0 (&0)` THEN
      ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC BOUND4 THEN REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
             free_in `BK:real` (concl th))) THEN ASM_REAL_ARITH_TAC;
          ASM_SIMP_TAC[REAL_LT_IMP_LE];
          MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
          MATCH_MP_TAC(REAL_ARITH `abs (x:real) <= &1 ==> &2 * abs x <= &2`)
              THEN
          MATCH_MP_TAC RE_POW_LE THEN MATCH_MP_TAC NORM_P THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[NORM_POS_LE]];
        SUBGOAL_THEN `V0 <= drop(sndcart(q:real^(1,1)finite_sum))` ASSUME_TAC
            THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_0; DROP_VEC;
            REAL_LE_REFL]]);;

let PAIR_SPLIT_OUTER_INTEGRABLE = prove
 (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\
       (!x. (K:real->real) real_continuous (atreal x))
     
     ==> (\t:real^1. Cx(K(abs(drop t))) *
             integral {v:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 <
                 drop v}
              (\v:real^1. Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t)))
                  / &2) pow 2)) *
              (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                                   sqrt(drop v - ((exp(drop t) - exp(--(drop
                                       t))) / &2) pow 2)) /
                           Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                           (r * (sqrt(&1 + drop v) - sqrt(drop v)))))))
         integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
    PAIR_SPLIT_KERNEL_ABS_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE o el 1 o CONJUNCTS o
             MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:real^1` THEN
    SUBGOAL_THEN
     `!y:real^1. pastecart x y IN {p:real^(1,1)finite_sum | ((exp(drop(fstcart
         p)) - exp(--(drop(fstcart p)))) / &2) pow 2 < drop(sndcart p)} <=>
                 y IN {v:real^1 | ((exp(drop x) - exp(--(drop x))) / &2) pow 2 <
                     drop v}`
    (fun th -> REWRITE_TAC[th; FSTCART_PASTECART; SNDCART_PASTECART;
                           INTEGRAL_RESTRICT_UNIV]) THENL
     [REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    ASM_SIMP_TAC[PAIR_SPLIT_DIAGONAL_FORMULA]);;

let PAIR_MODE_PSI_INTEGRABLE =
  let CX_RC1 = prove
   (`!(g:real^1->real) a. g real_continuous (at a) ==> (\p. Cx(g p)) continuous
       (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
  and RC1_COMP = prove
   (`!(h:real->real) (g:real^1->real) a.
       (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
       ==> (\p. h(g p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. (h:real->real)(g p)) = h o g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
  and RE_RC1 = prove
   (`!(q:real^1->complex) a. q continuous (at a) ==> (\p. Re(q p))
       real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. Re(q p)) = Re o q` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
        REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
  and DROP_RC = prove
   (`!a:real^1. (\p. drop p) real_continuous (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
                CONTINUOUS_AT_ID])
  and LOG_RC1 = prove
   (`!(g:real^1->real) a. g real_continuous (at a) /\ &0 < g a
       ==> (\p. log(g p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. log((g:real^1->real) p)) = log o g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL; REAL_CONTINUOUS_AT_LOG])
  and POS_LEMMA = prove
   (`!u. &0 < u + sqrt(&1 + u pow 2)`,
    GEN_TAC THEN MP_TAC(SPECL [`--u:real`; `&1 + (u:real) pow 2`] REAL_LT_RSQRT)
        THEN
    REAL_ARITH_TAC) in
  prove
   (`!(m:num) (K:real->real) (v:real^1).
       &0 < drop v /\ (!x. (K:real->real) real_continuous (atreal x))
       ==> (\x:real^1. Cx(K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 +
           (sqrt(drop v) * cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 +
               (sqrt(drop v) * cos(drop x)) pow 2), sqrt(drop v) * sin(drop x))
                   / Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v) *
                       cos(drop x)) pow 2)))
           integrable_on interval(lift(&0),lift pi)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_TRAD] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC CX_RC1;
      MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC DROP_RC;
      MATCH_ACCEPT_TAC (REWRITE_RULE[ETA_AX] DROP_RC);
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_NEG;
      MATCH_MP_TAC REAL_CONTINUOUS_ABS;
      MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_POW;
      MATCH_MP_TAC RE_RC1;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC LOG_RC1 THEN CONJ_TAC THENL
       [ALL_TAC; REWRITE_TAC[POS_LEMMA]];
      MATCH_MP_TAC RC1_COMP THEN CONJ_TAC THENL
       [FIRST(FIRST_ASSUM MATCH_ACCEPT_TAC :: map MATCH_ACCEPT_TAC
           [REAL_CONTINUOUS_AT_EXP;
          REAL_CONTINUOUS_AT_SQRT; REAL_CONTINUOUS_AT_COS;
          REAL_CONTINUOUS_AT_SIN]);
        ALL_TAC]]) THEN
    REWRITE_TAC[NETLIMIT_AT; CX_INJ; SQRT_EQ_0] THEN
    MP_TAC(SPEC `sqrt(drop v) * cos(drop y)` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC);;

let PAIR_ELLIPTIC_SPLIT_KERNEL_EQ =
  let PAIR_SPLIT_SWAP = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\
         (!x. (K:real->real) real_continuous (atreal x))
       ==> integral (:real^1)
            (\t:real^1. Cx(K(abs(drop t))) *
               integral {v:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                   < drop v}
                (\v:real^1. Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop
                    t))) / &2) pow 2)) *
                (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                                     sqrt(drop v - ((exp(drop t) - exp(--(drop
                                         t))) / &2) pow 2)) /
                             Cx(sqrt(&1 + drop v))) pow m)) *
                 f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v))))))) =
           integral (:real^1)
            (\v:real^1.
               integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                   < drop v}
                (\t:real^1. Cx(K(abs(drop t))) *
                 (Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2)
                     pow 2)) *
                (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                                     sqrt(drop v - ((exp(drop t) - exp(--(drop
                                         t))) / &2) pow 2)) /
                             Cx(sqrt(&1 + drop v))) pow m)) *
                 f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v))))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
      PAIR_SPLIT_KERNEL_ABS_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(TRANS (SYM(MATCH_MP FUBINI_INTEGRAL th))
                                      (MATCH_MP FUBINI_INTEGRAL_ALT th))) THEN
    MATCH_MP_TAC(MESON[] `(a:complex) = a' /\ b = b' ==> a = b ==> a' = b'`)
        THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THENL
     [X_GEN_TAC `x:real^1` THEN
      SUBGOAL_THEN
       `!y:real^1. pastecart x y IN {p:real^(1,1)finite_sum | ((exp(drop(fstcart
           p)) - exp(--(drop(fstcart p)))) / &2) pow 2 < drop(sndcart p)} <=>
                   y IN {v:real^1 | ((exp(drop x) - exp(--(drop x))) / &2) pow 2
                       < drop v}`
      (fun th -> REWRITE_TAC[th; FSTCART_PASTECART; SNDCART_PASTECART;
                             INTEGRAL_RESTRICT_UNIV]) THENL
       [REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART];
        ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      ASM_SIMP_TAC[PAIR_SPLIT_DIAGONAL_FORMULA];
      X_GEN_TAC `y:real^1` THEN
      SUBGOAL_THEN
       `!x:real^1. pastecart x y IN {p:real^(1,1)finite_sum | ((exp(drop(fstcart
           p)) - exp(--(drop(fstcart p)))) / &2) pow 2 < drop(sndcart p)} <=>
                   x IN {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                       < drop y}`
      (fun th -> REWRITE_TAC[th; FSTCART_PASTECART; SNDCART_PASTECART;
                             INTEGRAL_RESTRICT_UNIV]) THEN
      REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART]]) in
  let PAIR_SINH_LOG = prove
   (`!u:real.
       (exp(log(u + sqrt(&1 + u pow 2))) -
        exp(--(log(u + sqrt(&1 + u pow 2))))) / &2 = u /\
       (exp(log(u + sqrt(&1 + u pow 2))) +
        exp(--(log(u + sqrt(&1 + u pow 2))))) / &2 = sqrt(&1 + u pow 2)`,
    GEN_TAC THEN
    SUBGOAL_THEN `abs u < sqrt(&1 + u pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_RSQRT THEN REWRITE_TAC[REAL_POW2_ABS] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < u + sqrt(&1 + u pow 2)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_EXP_NEG] THEN
    MP_TAC(SPEC `&1 + (u:real) pow 2` SQRT_POW_2) THEN
    ANTS_TAC THENL [MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
                    ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_ARSINH_DERIVATIVE = prove
   (`!u:real. ((\u. log(u + sqrt(&1 + u pow 2))) has_real_derivative
               inv(sqrt(&1 + u pow 2))) (atreal u)`,
    GEN_TAC THEN
    SUBGOAL_THEN `abs u < sqrt(&1 + u pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_RSQRT THEN REWRITE_TAC[REAL_POW2_ABS] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &1 + (u:real) pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&1 + (u:real) pow 2` SQRT_POW_2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    REAL_DIFF_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    SUBGOAL_THEN `~(sqrt(&1 + u pow 2) = &0) /\ ~(u + sqrt(&1 + u pow 2) = &0)`
    MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (is_eq o concl)) THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_ARSINH_COS_DERIVATIVE = prove
   (`!(v:real) (x:real).
       ((\x. log(sqrt v * cos x + sqrt(&1 + (sqrt v * cos x) pow 2)))
        has_real_derivative
        (sqrt v * --(sin x)) * inv(sqrt(&1 + (sqrt v * cos x) pow 2))) (atreal
            x)`,
    REPEAT GEN_TAC THEN
    MP_TAC(SPEC `x:real` (CONJUNCT2 (INST
      [`\x:real. sqrt v * cos x`,`f:real->real`;
       `sqrt v * --(sin x)`,`f':real`]
      (SPEC_ALL (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV
          PAIR_ARSINH_DERIVATIVE))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_COS]) in
  let PAIR_LIFT_CONTINUOUS_OF_DIFF = prove
   (`!g:real->real.
       (!y. g real_differentiable atreal y)
       ==> (\x:real^1. lift(g(drop x))) continuous_on (:real^1)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`g:real->real`; `(:real)`] REAL_CONTINUOUS_ON) THEN
    REWRITE_TAC[o_DEF; IMAGE_LIFT_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV; IN_UNIV]
        THEN
    ASM_SIMP_TAC[REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL]) in
  let PAIR_SLICE_SUBSTITUTION = prove
   (`!(H:real->complex) (v:real).
       &0 < v /\ (\t:real^1. H(drop t)) continuous_on (:real^1)
       ==> (\t:real^1. Cx(inv(sqrt(v - ((exp(drop t) - exp(--(drop t))) / &2)
           pow 2))) * (H:real->complex)(drop t)) absolutely_integrable_on
               {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 < v} /\
           integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 <
               v} (\t:real^1. Cx(inv(sqrt(v - ((exp(drop t) - exp(--(drop t))) /
                   &2) pow 2))) * (H:real->complex)(drop t)) =
           integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(inv(sqrt(&1 +
               (sqrt v * cos(drop x)) pow 2))) * (H:real->complex)(log(sqrt v *
                   cos(drop x) + sqrt(&1 + (sqrt v * cos(drop x)) pow 2)))) /\
           (\x:real^1. Cx(inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))) *
               (H:real->complex)(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v *
                   cos(drop x)) pow 2)))) absolutely_integrable_on
                       (interval(lift(&0),lift pi))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sqrt v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^1. ((\x:real^1. lift(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v
         * cos(drop x)) pow 2)))) has_vector_derivative lift((sqrt v *
             --(sin(drop x))) * inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))))
                 (at x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^1` THEN
      MP_TAC(SPECL [`v:real`; `drop x`] PAIR_ARSINH_COS_DERIVATIVE) THEN
      REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF; LIFT_DROP] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^1. x IN interval(lift(&0),lift pi)
        ==> abs((sqrt v * --(sin(drop x))) * inv(sqrt(&1 + (sqrt v * cos(drop
            x)) pow 2))) % (Cx(inv(sqrt(v - ((exp(log(sqrt v * cos(drop x) +
                sqrt(&1 + (sqrt v * cos(drop x)) pow 2))) - exp(--(log(sqrt v *
                    cos(drop x) + sqrt(&1 + (sqrt v * cos(drop x)) pow 2))))) /
                        &2) pow 2))) * (H:real->complex)(log(sqrt v * cos(drop
                            x) + sqrt(&1 + (sqrt v * cos(drop x)) pow 2)))) =
                                Cx(inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2)))
                                    * (H:real->complex)(log(sqrt v * cos(drop x)
                                        + sqrt(&1 + (sqrt v * cos(drop x)) pow
                                            2)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
         STRIP_TAC THEN
      REWRITE_TAC[PAIR_SINH_LOG] THEN
      SUBGOAL_THEN `&0 < sin(drop x)` ASSUME_TAC THENL
       [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `sqrt(v - (sqrt v * cos(drop x)) pow 2) = sqrt v * sin(drop
          x)` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
          REWRITE_TAC[REAL_POW_MUL] THEN ASM_SIMP_TAC[SQRT_POW_2;
              REAL_LT_IMP_LE] THEN
          MP_TAC(SPEC `drop x` SIN_CIRCLE) THEN CONV_TAC REAL_RING];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))`
          ASSUME_TAC THENL
       [REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC SQRT_POS_LT THEN
        MP_TAC(SPEC `sqrt v * cos(drop x)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < sqrt v * sin(drop x)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_MUL_RNEG; REAL_MUL_LNEG; REAL_ABS_NEG] THEN
      UNDISCH_TAC `&0 < inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))` THEN
      UNDISCH_TAC `&0 < sqrt v * sin(drop x)` THEN
      SPEC_TAC(`inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))`,`b:real`) THEN
      SPEC_TAC(`sqrt v * sin(drop x)`,`a:real`) THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `abs((a:real) * b) = a * b` SUBST1_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) ==> abs x = x`) THEN
           ASM_SIMP_TAC[REAL_LT_MUL];
        ALL_TAC] THEN
      UNDISCH_TAC `&0 < (a:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\x:real^1. Cx(inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))) *
        (H:real->complex)(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v *
            cos(drop x)) pow 2)))) continuous_on (:real^1)` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
        MP_TAC(ISPEC `\y:real. inv(sqrt(&1 + (sqrt v * cos y) pow 2))`
          PAIR_LIFT_CONTINUOUS_OF_DIFF) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        X_GEN_TAC `y:real` THEN REWRITE_TAC[real_differentiable] THEN
        MP_TAC(DISCH_ALL(REAL_DIFF_CONV
         `((\y. inv(sqrt(&1 + (sqrt v * cos y) pow 2))) has_real_derivative f)
             (atreal y)`)) THEN
        SUBGOAL_THEN `&0 < &1 + (sqrt v * cos y) pow 2` ASSUME_TAC THENL
         [MP_TAC(SPEC `sqrt v * cos y` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
             ALL_TAC] THEN
        ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ] THEN MESON_TAC[];
        SUBGOAL_THEN
         `(\x:real^1. (H:real->complex)(log(sqrt v * cos(drop x) + sqrt(&1 +
             (sqrt v * cos(drop x)) pow 2)))) =
          (\t:real^1. H(drop t)) o (\x:real^1. lift(log(sqrt v * cos(drop x) +
              sqrt(&1 + (sqrt v * cos(drop x)) pow 2))))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC]
            THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [MP_TAC(ISPEC `\y:real. log(sqrt v * cos y + sqrt(&1 + (sqrt v * cos y)
             pow 2))`
            PAIR_LIFT_CONTINUOUS_OF_DIFF) THEN
          REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          X_GEN_TAC `y:real` THEN REWRITE_TAC[real_differentiable] THEN
          MESON_TAC[PAIR_ARSINH_COS_DERIVATIVE];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
          ASM_REWRITE_TAC[SUBSET_UNIV]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\x:real^1. Cx(inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2))) *
        (H:real->complex)(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v *
            cos(drop x)) pow 2)))) absolutely_integrable_on
                interval(lift(&0),lift pi)` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `interval[lift(&0),lift pi]` THEN
      REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED] THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_INTERVAL] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. Cx(inv(sqrt(v - ((exp(drop t) - exp(--(drop t))) / &2) pow
         2))) * (H:real->complex)(drop t)`;
      `\x:real^1. lift(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v * cos(drop
          x)) pow 2)))`;
      `\y:real. (sqrt v * --(sin y)) * inv(sqrt(&1 + (sqrt v * cos y) pow 2))`;
      `interval(lift(&0),lift pi)`;
      `integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(inv(sqrt(&1 + (sqrt
          v * cos(drop x)) pow 2))) * (H:real->complex)(log(sqrt v * cos(drop x)
              + sqrt(&1 + (sqrt v * cos(drop x)) pow 2))))`]
     HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_INTERVAL];
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; LIFT_EQ] THEN
        MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o BETA_RULE o AP_TERM `\w:real. (exp w - exp(--w))
            / &2` o
                      check (is_eq o concl)) THEN
        REWRITE_TAC[PAIR_SINH_LOG] THEN
        ASM_SIMP_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ] THEN
        DISCH_TAC THEN REWRITE_TAC[GSYM DROP_EQ] THEN MATCH_MP_TAC COS_INJ_PI
            THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV)
            THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\x:real^1. lift(log(sqrt v * cos(drop x) + sqrt(&1 +
        (sqrt v * cos(drop x)) pow 2)))) (interval(lift(&0),lift pi)) =
            {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 < v}`
                SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP]
         THEN
      X_GEN_TAC `t:real^1` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[LIFT_DROP; PAIR_SINH_LOG] THEN
        SUBGOAL_THEN `&0 < sin(drop x)` ASSUME_TAC THENL
         [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(sqrt v * cos(drop x)) pow 2 = v - v * sin(drop x) pow 2`
            SUBST1_TAC THENL
         [REWRITE_TAC[REAL_POW_MUL] THEN ASM_SIMP_TAC[SQRT_POW_2;
             REAL_LT_IMP_LE] THEN
          MP_TAC(SPEC `drop x` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < a ==> (v:real) - a < v`) THEN
        ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT];
        DISCH_TAC THEN
        EXISTS_TAC `lift(acs(((exp(drop t) - exp(--(drop t))) / &2) / sqrt v))`
            THEN
        SUBGOAL_THEN `abs(((exp(drop t) - exp(--(drop t))) / &2) / sqrt v) < &1`
            ASSUME_TAC THENL
         [UNDISCH_TAC `((exp(drop t) - exp(--(drop t))) / &2) pow 2 < v` THEN
             SPEC_TAC(`(exp(drop t) - exp(--(drop t))) / &2`,`s:real`) THEN
          GEN_TAC THEN DISCH_TAC THEN
          ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < (x:real) ==> abs x = x`;
                       REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LT_RSQRT THEN ASM_REWRITE_TAC[REAL_POW2_ABS];
          ALL_TAC] THEN
        REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `cos(acs(((exp(drop t) - exp(--(drop t))) / &2) / sqrt v))
            = ((exp(drop t) - exp(--(drop t))) / &2) / sqrt v` SUBST1_TAC THENL
         [MATCH_MP_TAC COS_ACS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_FIELD `&0 < a ==> a * (b / a) = b`] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `sqrt(&1 + ((exp(drop t) - exp(--(drop t))) / &2) pow 2)
             = (exp(drop t) + exp(--(drop t))) / &2`
          SUBST1_TAC THENL
           [MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
             [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
              MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_EXP_POS_LE];
              MP_TAC(SPEC `drop t` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_FIELD];
            ALL_TAC] THEN
          SUBGOAL_THEN `(exp(drop t) - exp(--(drop t))) / &2 + (exp(drop t) +
              exp(--(drop t))) / &2 = exp(drop t)`
          SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[LOG_EXP; LIFT_DROP];
          MATCH_MP_TAC ACS_BOUNDS_LT THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
        EXISTS_TAC `\x:real^1. Cx(inv(sqrt(&1 + (sqrt v * cos(drop x)) pow 2)))
            * (H:real->complex)(log(sqrt v * cos(drop x) + sqrt(&1 + (sqrt v *
                cos(drop x)) pow 2)))` THEN ASM_SIMP_TAC[LIFT_DROP];
        MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[LIFT_DROP]];
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  let PAIR_SPLIT_SLICE_EVAL =
    let CX_RC1 = prove
     (`!(g:real^1->real) a. g real_continuous (at a) ==> (\p. Cx(g p))
         continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
    and RC1_COMP = prove
     (`!(h:real->real) (g:real^1->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and RE_RC1 = prove
     (`!(q:real^1->complex) a. q continuous (at a) ==> (\p. Re(q p))
         real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. Re(q p)) = Re o q` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
          REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
    and DROP_RC = prove
     (`!a:real^1. (\p. drop p) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
                  CONTINUOUS_AT_ID]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real) (v:real^1).
         &0 < drop v /\ (!x. (K:real->real) real_continuous (atreal x))
         ==> integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 <
             drop v}
              (\t:real^1. Cx(K(abs(drop t))) *
             (Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2) pow
                 2)) *
              (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                  sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2) pow 2)) /
                      Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v))))))) =
             integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
                 (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v)
                     * cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop
                         v) * cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                             Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 +
                                 (sqrt(drop v) * cos(drop x)) pow 2)))) *
             f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v))))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\s:real. Cx(K(abs(s)) * r * &2 *
        Re((complex((exp(s) + exp(--(s))) / &2,
                    sqrt(drop v - ((exp(s) - exp(--(s))) / &2) pow 2)) /
            Cx(sqrt(&1 + drop v))) pow m))`; `drop v`] PAIR_SLICE_SUBSTITUTION)
                THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN REWRITE_TAC[IN_UNIV]
            THEN
        X_GEN_TAC `y:real^1` THEN REWRITE_TAC[COMPLEX_TRAD] THEN
        REPEAT(FIRST
         [MATCH_MP_TAC CX_RC1;
          MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
          MATCH_ACCEPT_TAC CONTINUOUS_CONST;
          MATCH_ACCEPT_TAC DROP_RC;
          MATCH_ACCEPT_TAC (REWRITE_RULE[ETA_AX] DROP_RC);
          MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_NEG;
          MATCH_MP_TAC REAL_CONTINUOUS_ABS;
          MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
          MATCH_MP_TAC REAL_CONTINUOUS_POW;
          MATCH_MP_TAC RE_RC1;
          MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
          MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
          MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
          MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
          MATCH_MP_TAC RC1_COMP THEN CONJ_TAC THENL
           [FIRST(FIRST_ASSUM MATCH_ACCEPT_TAC :: map MATCH_ACCEPT_TAC
               [REAL_CONTINUOUS_AT_EXP;
              REAL_CONTINUOUS_AT_SQRT]);
            ALL_TAC]]) THEN
        REWRITE_TAC[NETLIMIT_AT; CX_INJ; SQRT_EQ_0] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 < drop
           v}
          (\t:real^1. (Cx(inv(sqrt(drop v - ((exp(drop t) - exp(--(drop t))) /
              &2) pow 2))) * Cx(K(abs(drop t)) * r * &2 *
        Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                    sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2) pow 2))
                        /
            Cx(sqrt(&1 + drop v))) pow m))) *
                      f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0)
                          (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[real_div; CX_MUL] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_COMPLEX_RMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]
          THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
      REWRITE_TAC[PAIR_SINH_LOG] THEN
      SUBGOAL_THEN `&0 < sin(drop x)` ASSUME_TAC THENL
       [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `sqrt(drop v - (sqrt(drop v) * cos(drop x)) pow 2) =
          sqrt(drop v) * sin(drop x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
             SQRT_POS_LE];
          REWRITE_TAC[REAL_POW_MUL] THEN ASM_SIMP_TAC[SQRT_POW_2;
              REAL_LT_IMP_LE] THEN
          MP_TAC(SPEC `drop x` SIN_CIRCLE) THEN CONV_TAC REAL_RING];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
      CONV_TAC REAL_RING) in
  let PAIR_SPLIT_INNER_INTEGRABLE = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\
         (!x. (K:real->real) real_continuous (atreal x))
       ==> (\v:real^1.
               integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                   < drop v}
                (\t:real^1. Cx(K(abs(drop t))) *
                 (Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2)
                     pow 2)) *
                (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                                     sqrt(drop v - ((exp(drop t) - exp(--(drop
                                         t))) / &2) pow 2)) /
                             Cx(sqrt(&1 + drop v))) pow m)) *
                 f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v))))))))
           integrable_on (:real^1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
      PAIR_SPLIT_KERNEL_ABS_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE o el 1 o CONJUNCTS o
               MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `y:real^1` THEN
      SUBGOAL_THEN
       `!x:real^1. pastecart x y IN {p:real^(1,1)finite_sum | ((exp(drop(fstcart
           p)) - exp(--(drop(fstcart p)))) / &2) pow 2 < drop(sndcart p)} <=>
                   x IN {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                       < drop y}`
      (fun th -> REWRITE_TAC[th; FSTCART_PASTECART; SNDCART_PASTECART;
                             INTEGRAL_RESTRICT_UNIV]) THEN
      REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART]) in
  let PAIR_SPLIT_SIDE_EVEN = prove
   (`!(m:num) (f:real^2^2->complex) (j:num) (r:real) (K:real->real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ 2 <= j /\ EVEN(j + m) /\ &0
           < r /\
       (!x. (K:real->real) real_continuous (atreal x))
       ==> integral (:real^1)
            (\t:real^1. Cx(K(abs(drop t))) *
               (split_transform f (r * exp(drop t)) (r * exp(--(drop t))) +
                --Cx(&1) pow j *
                split_transform f (--(r * exp(drop t))) (--(r * exp(--(drop
                    t)))))) =
           Cx(&2) * integral (:real^1)
            (\v:real^1.
               integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2
                   < drop v}
                (\t:real^1. Cx(K(abs(drop t))) *
                 (Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2)
                     pow 2)) *
                (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                                     sqrt(drop v - ((exp(drop t) - exp(--(drop
                                         t))) / &2) pow 2)) /
                             Cx(sqrt(&1 + drop v))) pow m)) *
                 f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v))))))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (&j:real) - &1` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
      PAIR_SPLIT_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
      PAIR_SPLIT_OUTER_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_COMPLEX_LMUL th)])
        THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `drop t`; `j:num`]
      PAIR_SPLIT_PARITY_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE; REAL_ARITH `(&1:real) + &1 =
        &2`] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]) in
  let PAIR_SPLIT_V_SLICE = prove
   (`!(m:num) (f:real^2^2->complex) (r:real) (K:real->real) (v:real^1).
       (!x. (K:real->real) real_continuous (atreal x)) ==>
       integral {t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 < drop
           v}
        (\t:real^1. Cx(K(abs(drop t))) *
             (Cx(r / sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2) pow
                 2)) *
              (Cx(&2 * Re((complex((exp(drop t) + exp(--(drop t))) / &2,
                  sqrt(drop v - ((exp(drop t) - exp(--(drop t))) / &2) pow 2)) /
                      Cx(sqrt(&1 + drop v))) pow m)) *
               f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v))))))) =
       if &0 < drop v
       then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
           (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
               cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                   cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) / Cx(sqrt(&1
                       + drop v))) pow m) / sqrt(&1 + (sqrt(drop v) * cos(drop
                           x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
                         (r * (sqrt(&1 + drop v) - sqrt(drop v))))
       else Cx(&0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC PAIR_SPLIT_SLICE_EVAL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `{t:real^1 | ((exp(drop t) - exp(--(drop t))) / &2) pow 2 <
          drop v} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        X_GEN_TAC `t:real^1` THEN
        MP_TAC(SPEC `(exp(drop t) - exp(--(drop t))) / &2` REAL_LE_POW_2) THEN
            ASM_REAL_ARITH_TAC;
        REWRITE_TAC[INTEGRAL_EMPTY; COMPLEX_VEC_0]]]) in
    let INT_CX2 = prove
     (`!(f:real^1->real) s a b.
         (\x. Cx(f x)) integrable_on s
         ==> integral s (\x. Cx(a * b * f x)) =
             Cx(a * b) * integral s (\x. Cx(f x))`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; CX_MUL; COMPLEX_MUL_ASSOC])
    and INT_E = prove
     (`!(f:real^1->real) s.
         (\x. Cx(inv(&8 * pi)) * Cx(&8 * pi * f x)) integrable_on s
         ==> !w. integral s (\x. w * Cx(&8 * pi * f x)) =
                 (w * Cx(&8 * pi)) * integral s (\x. Cx(f x))`,
      REPEAT GEN_TAC THEN
      SUBGOAL_THEN `!x:real^1. Cx(inv(&8 * pi)) * Cx(&8 * pi * f x) = Cx(f x)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
        MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; CX_MUL; COMPLEX_MUL_ASSOC]) in
    prove
     (`!(m:num) (f:real^2^2->complex) (j:num) (r:real) (K:real->real).
         smooth_compact_gl2r f /\ so2_bi_weight m f /\ 2 <= j /\
         EVEN(j + m) /\ &0 < r /\ (!x. K real_continuous (atreal x)) /\
         (!v:real^1. &0 < drop v
       ==> integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx((sin(drop th) *
                            Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                                drop v)) / Cx(sqrt(&1 + drop v))) pow m) /
                            sqrt(sin(drop th) pow 2 + drop v)) *
                           (sin((&j - &1) * drop th) / sin(drop th)))) =
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 +
                 (sqrt(drop v) * cos(drop x)) pow 2)))) *
                          Re((complex(sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                              2), sqrt(drop v) * sin(drop x)) / Cx(sqrt(&1 +
                                  drop v))) pow m) /
                          sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))
         ==> integral (interval[lift(&0),lift pi])
               (\th:real^1. elliptic_transform f r (drop th) *
                            Cx(sin((&j - &1) * drop th) / sin(drop th))) =
             Cx(&2 * pi / r) *
             integral (:real^1)
               (\t:real^1. Cx(K(abs(drop t))) *
                  (split_transform f (r * exp(drop t)) (r * exp(--(drop t))) +
                   --Cx(&1) pow j *
                   split_transform f (--(r * exp(drop t))) (--(r * exp(--(drop
                       t))))))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `1 <= j` ASSUME_TAC THENL
       [UNDISCH_TAC `2 <= j` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (&j:real) - &1` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_LE]; ALL_TAC] THEN
      MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `j:num`; `r:real`;
                    `K:real->real`] PAIR_SPLIT_SIDE_EVEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[UNDISCH(SPEC_ALL PAIR_SPLIT_V_SLICE)] THEN
      MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
        PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V0:real`) THEN
      MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `j:num`;
                    `max (V0:real) (&1)`] PAIR_ELLIPTIC_SWAP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REAL_ARITH_TAC;
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `integral (:real^1) (\v:real^1. (if &0 < drop v
         then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
             (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                 cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                     cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                         Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v)
                             * cos(drop x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
            (r * (sqrt(&1 + drop v) - sqrt(drop v))))
         else Cx(&0))) =
        integral (interval[lift(&0),lift(max V0 (&1))]) (\v:real^1. (if &0 <
            drop v
         then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
             (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                 cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                     cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                         Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v)
                             * cos(drop x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
            (r * (sqrt(&1 + drop v) - sqrt(drop v))))
         else Cx(&0)))`
      SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; IN_UNIV] THEN X_GEN_TAC `v:real^1` THEN
        ASM_CASES_TAC `v IN interval[lift(&0),lift(max V0 (&1))]` THEN
            ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(v IN interval[lift(&0),lift(max V0 (&1))])` THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN
        REWRITE_TAC[] THEN
        MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> w * z = Cx(&0)`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(\v:real^1. (if &0 < drop v
         then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
             (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                 cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                     cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                         Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v)
                             * cos(drop x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
            (r * (sqrt(&1 + drop v) - sqrt(drop v))))
         else Cx(&0))) integrable_on interval[lift(&0),lift(max V0 (&1))]`
             ASSUME_TAC THENL
       [MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC `(:real^1)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
          PAIR_SPLIT_INNER_INTEGRABLE) THEN
        ASM_REWRITE_TAC[UNDISCH(SPEC_ALL PAIR_SPLIT_V_SLICE)];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `Cx(&2 * pi / r) * Cx(&2) * integral (interval[lift(&0),lift(max V0
           (&1))]) (\v:real^1. (if &0 < drop v
         then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
             (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                 cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                     cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                         Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v)
                             * cos(drop x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
            (r * (sqrt(&1 + drop v) - sqrt(drop v))))
         else Cx(&0))) =
        integral (interval[lift(&0),lift(max V0 (&1))]) (\v:real^1. Cx(&2 * pi /
            r) * Cx(&2) * (if &0 < drop v
         then integral (interval(lift(&0),lift pi)) (\x:real^1. Cx(&2 * r *
             (K(abs(log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                 cos(drop x)) pow 2)))) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                     cos(drop x)) pow 2), sqrt(drop v) * sin(drop x)) /
                         Cx(sqrt(&1 + drop v))) pow m) / sqrt(&1 + (sqrt(drop v)
                             * cos(drop x)) pow 2)))) *
            f(ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v))) (&0) (&0)
            (r * (sqrt(&1 + drop v) - sqrt(drop v))))
         else Cx(&0)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; INTEGRABLE_COMPLEX_LMUL]; ALL_TAC]
           THEN
      REWRITE_TAC[COMPLEX_SUB_0] THEN
      MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{lift(&0)}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_INTERVAL_1; IN_SING; LIFT_DROP]
          THEN
      X_GEN_TAC `v:real^1` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < drop v` ASSUME_TAC THENL
       [UNDISCH_TAC `~(v = lift(&0))` THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP]
           THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`m:num`; `j:num`; `drop v`; `Cx(inv(&8 * pi))`]
        PAIR_ELLIPTIC_SLICE_INTEGRABLE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INT_E o
                 MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM(MP_TAC o SPEC `v:real^1` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `pi`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`m:num`; `K:real->real`; `v:real^1`]
          PAIR_MODE_PSI_INTEGRABLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP INT_CX2) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `Cx(&8 * pi) = Cx(&2 * pi / r) * Cx(&2) * Cx(&2 * r)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN UNDISCH_TAC `&0 < (r:real)` THEN
        CONV_TAC REAL_FIELD;
        REWRITE_TAC[COMPLEX_MUL_AC]]);;

let PAIR_MODE_HYP_INTEGRABLE =
  let CX_RC1 = prove
   (`!(g:real^1->real) a. g real_continuous (at a) ==> (\p. Cx(g p)) continuous
       (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
  and RC1_COMP = prove
   (`!(h:real->real) (g:real^1->real) a.
       (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
       ==> (\p. h(g p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. (h:real->real)(g p)) = h o g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
  and RE_RC1 = prove
   (`!(q:real^1->complex) a. q continuous (at a) ==> (\p. Re(q p))
       real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. Re(q p)) = Re o q` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
        REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
  and DROP_RC = prove
   (`!a:real^1. (\p. drop p) real_continuous (at a)`,
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
                CONTINUOUS_AT_ID])
  and LOG_RC1 = prove
   (`!(g:real^1->real) a. g real_continuous (at a) /\ &0 < g a
       ==> (\p. log(g p)) real_continuous (at a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^1. log((g:real^1->real) p)) = log o g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL; REAL_CONTINUOUS_AT_LOG])
  and POS_LEMMA = prove
   (`!u. &0 < u + sqrt(&1 + u pow 2)`,
    GEN_TAC THEN MP_TAC(SPECL [`--u:real`; `&1 + (u:real) pow 2`] REAL_LT_RSQRT)
        THEN
    REAL_ARITH_TAC) in

  prove
   (`!(K:real->real) (m:num) (w:real).
       (!t. K real_continuous (atreal t)) /\ &0 < w
       ==> (\x:real^1. Cx(K(log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
           cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w * cos(drop x))
               pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w))) pow m) / sqrt(&1
                   + (sqrt w * cos(drop x)) pow 2)))
           integrable_on interval(lift(&0),lift pi)`,
    REPEAT STRIP_TAC THEN TRY(REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL]) THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_TRAD] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC CX_RC1;
      MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC DROP_RC;
      MATCH_ACCEPT_TAC (REWRITE_RULE[ETA_AX] DROP_RC);
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_NEG;
      MATCH_MP_TAC REAL_CONTINUOUS_ABS;
      MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_POW;
      MATCH_MP_TAC RE_RC1;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC LOG_RC1 THEN CONJ_TAC THENL
       [ALL_TAC; REWRITE_TAC[POS_LEMMA]];
      MATCH_MP_TAC RC1_COMP THEN CONJ_TAC THENL
       [FIRST(map MATCH_ACCEPT_TAC [REAL_CONTINUOUS_AT_EXP;
          REAL_CONTINUOUS_AT_SQRT; REAL_CONTINUOUS_AT_COS;
          REAL_CONTINUOUS_AT_SIN]) ORELSE FIRST_ASSUM MATCH_ACCEPT_TAC;
        ALL_TAC]]) THEN
    REWRITE_TAC[NETLIMIT_AT; CX_INJ; SQRT_EQ_0] THEN
    MP_TAC(SPEC `sqrt w * cos(drop y)` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC);;

let PAIR_MODE_KERNELS =
  let EXPCOMP = prove
   (`!(f:real->real) (x:real). f real_continuous (atreal x)
       ==> (\t. exp(f t)) real_continuous (atreal x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real->real`; `exp`; `x:real`]
      REAL_CONTINUOUS_ATREAL_COMPOSE) THEN
    ASM_REWRITE_TAC[REAL_CONTINUOUS_AT_EXP; o_DEF]) in
  let ABSC = prove
   (`!x:real. abs real_continuous (atreal x)`,
    GEN_TAC THEN MP_TAC(ISPECL [`atreal x`; `\t:real. t`] REAL_CONTINUOUS_ABS)
        THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_ID; ETA_AX]) in
  let RC_TAC =
    REWRITE_TAC[real_div] THEN
    REPEAT(FIRST [MATCH_ACCEPT_TAC REAL_CONTINUOUS_AT_ID;
                  MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
                  MATCH_ACCEPT_TAC ABSC;
                  MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
                  MATCH_MP_TAC REAL_CONTINUOUS_LMUL;
                  MATCH_MP_TAC REAL_CONTINUOUS_RMUL;
                  MATCH_MP_TAC REAL_CONTINUOUS_NEG;
                  MATCH_MP_TAC REAL_CONTINUOUS_ABS;
                  MATCH_MP_TAC EXPCOMP]) in
  prove
   (`(!(n:num) (x:real). (\t. exp(--(&n * abs t))) real_continuous (atreal x))
       /\
     (!(n:num) (x:real).
        (\t. (exp(&n * t) + exp(--(&n * t))) / &2) real_continuous (atreal x))
            /\
     (!(k:num) (t:real).
        exp(--(&(k + 2) * abs t)) + exp(--(&k * abs t)) =
        (exp t + exp(--t)) * exp(--(&(k + 1) * abs t))) /\
     (!(k:num) (t:real).
        (exp(&(k + 2) * t) + exp(--(&(k + 2) * t))) / &2 +
        (exp(&k * t) + exp(--(&k * t))) / &2 =
        (exp t + exp(--t)) * ((exp(&(k + 1) * t) + exp(--(&(k + 1) * t))) /
            &2))`,
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [RC_TAC;
      RC_TAC;
      REWRITE_TAC[REAL_ADD_RDISTRIB; GSYM REAL_EXP_ADD; GSYM REAL_OF_NUM_ADD]
          THEN
      MATCH_MP_TAC(REAL_ARITH
       `!a b c d:real. (a = c /\ b = d) \/ (a = d /\ b = c) ==> a + b = c + d`)
           THEN
      REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN
      ((DISJ1_TAC THEN CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING) ORELSE
       (DISJ2_TAC THEN CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING));
      REWRITE_TAC[ARITH_RULE `(k:num) + 2 = (k + 1) + 1`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; REAL_NEG_ADD; REAL_EXP_ADD;
                  REAL_EXP_NEG] THEN
      MP_TAC(SPEC `t:real` REAL_EXP_NZ) THEN
      MP_TAC(SPEC `&k * t:real` REAL_EXP_NZ) THEN
      CONV_TAC REAL_FIELD]);;

let PAIR_MODE_CLAIM =
  let PAIR_RE_POW_REC = prove
   (`!(z:complex) (m:num).
       norm z = &1
       ==> &2 * Re z * Re(z pow (m + 1)) = Re(z pow (m + 2)) + Re(z pow m)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cnj z * z = Cx(&1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; COMPLEX_POW_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:complex) pow m = cnj z * z pow (m + 1) /\
                  z pow (m + 2) = z * z pow (m + 1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_POW_2] THEN
      UNDISCH_TAC `cnj z * z = Cx(&1)` THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RE_ADD; GSYM COMPLEX_ADD_RDISTRIB; COMPLEX_ADD_CNJ] THEN
    REWRITE_TAC[RE_MUL_CX; REAL_MUL_ASSOC]) in
  let PAIR_CHEB_MODE_REC = prove
   (`!(w:real) (th:real) (k:num) (m:num).
       &0 < w
       ==> Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow (m
           + 1)) * sin(&(k + 2) * th) / sqrt(sin th pow 2 + w) +
           Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow (m
               + 1)) * sin(&k * th) / sqrt(sin th pow 2 + w) =
           sqrt(&1 + w) *
           (Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow
               (m + 2)) * sin(&(k + 1) * th) / sqrt(sin th pow 2 + w) +
            Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow
                m) * sin(&(k + 1) * th) / sqrt(sin th pow 2 + w)) /\
           Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow 0)
               * sin(&(k + 2) * th) / sqrt(sin th pow 2 + w) +
           Re((complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))) pow 0)
               * sin(&k * th) / sqrt(sin th pow 2 + w) =
           &2 * sqrt(&1 + w) * Re((complex(cos th,sqrt(sin th pow 2 + w)) /
               Cx(sqrt(&1 + w))) pow 1) * sin(&(k + 1) * th) / sqrt(sin th pow 2
                   + w)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `z = complex(cos th,sqrt(sin th pow 2 + w)) / Cx(sqrt(&1 + w))`
        THEN
    SUBGOAL_THEN `&0 < sqrt(&1 + w)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(sin th pow 2 + w) pow 2 = sin th pow 2 + w` ASSUME_TAC
        THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN MP_TAC(SPEC `sin th` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[complex_norm; RE; IM] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `cos th pow 2 + sin th pow 2 + w = &1 + w` SUBST1_TAC THENL
       [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_DIV_REFL;
          REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `cos th = sqrt(&1 + w) * Re z` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN REWRITE_TAC[RE_DIV_CX; RE] THEN
      UNDISCH_TAC `&0 < sqrt(&1 + w)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `sin(&(k + 2) * th) + sin(&k * th) = &2 * cos th * sin(&(k + 1)
        * th)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&(k + 2) * (th:real) = &(k + 1) * th + th /\
                    &k * th = &(k + 1) * th - th`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SIN_ADD; SIN_SUB] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`z:complex`; `m:num`] PAIR_RE_POW_REC) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_1; complex_pow; RE_CX] THEN
    REWRITE_TAC[real_div] THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 * Re z * Re(z pow (m + 1)) = Re(z pow (m + 2)) + Re(z pow m)`;
      `cos th = sqrt(&1 + w) * Re z`;
      `sin(&(k + 2) * th) + sin(&k * th) = &2 * cos th * sin(&(k + 1) * th)`]
          THEN
    CONV_TAC REAL_RING) in
  let PAIR_HYP_MODE_REC = prove
   (`!(w:real) (x:real) (K:num->real->real) (k:num) (m:num).
       &0 < w /\ (!t. K (k + 2) t + K k t = (exp t + exp(--t)) * K (k + 1) t)
       ==> K (k + 2) (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2))) *
           Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x) /
               Cx(sqrt(&1 + w))) pow (m + 1)) / sqrt(&1 + (sqrt w * cos x) pow
                   2) +
           K k (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2))) *
               Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x) /
                   Cx(sqrt(&1 + w))) pow (m + 1)) / sqrt(&1 + (sqrt w * cos x)
                       pow 2) =
           sqrt(&1 + w) *
           (K (k + 1) (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2)))
               * Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x) /
                   Cx(sqrt(&1 + w))) pow (m + 2)) / sqrt(&1 + (sqrt w * cos x)
                       pow 2) +
            K (k + 1) (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2)))
                * Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x)
                    / Cx(sqrt(&1 + w))) pow m) / sqrt(&1 + (sqrt w * cos x) pow
                        2)) /\
           K (k + 2) (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2))) *
               Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x) /
                   Cx(sqrt(&1 + w))) pow 0) / sqrt(&1 + (sqrt w * cos x) pow 2)
                       +
           K k (log(sqrt w * cos x + sqrt(&1 + (sqrt w * cos x) pow 2))) *
               Re((complex(sqrt(&1 + (sqrt w * cos x) pow 2),sqrt w * sin x) /
                   Cx(sqrt(&1 + w))) pow 0) / sqrt(&1 + (sqrt w * cos x) pow 2)
                       =
           &2 * sqrt(&1 + w) * K (k + 1) (log(sqrt w * cos x + sqrt(&1 + (sqrt w
               * cos x) pow 2))) * Re((complex(sqrt(&1 + (sqrt w * cos x) pow
                   2),sqrt w * sin x) / Cx(sqrt(&1 + w))) pow 1) / sqrt(&1 +
                       (sqrt w * cos x) pow 2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = sqrt w * cos x` THEN
    SUBGOAL_THEN `&0 < U + sqrt(&1 + U pow 2)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`--U:real`; `&1 + (U:real) pow 2`] REAL_LT_RSQRT) THEN
         REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&1 + U pow 2) pow 2 = &1 + U pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN MP_TAC(SPEC `U:real` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `Q = sqrt(&1 + U pow 2)` THEN
    ABBREV_TAC `W = log(U + Q)` THEN
    ABBREV_TAC `z = complex(Q,sqrt w * sin x) / Cx(sqrt(&1 + w))` THEN
    SUBGOAL_THEN `&0 < sqrt(&1 + w)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt w pow 2 = w` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `exp W + exp(--W) = &2 * Q` ASSUME_TAC THENL
     [EXPAND_TAC "W" THEN ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < (U:real) + Q`; `(Q:real) pow 2 = &1 + U pow
          2`] THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[complex_norm; RE; IM] THEN
      SUBGOAL_THEN `Q pow 2 + (sqrt w * sin x) pow 2 = &1 + w` SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(Q:real) pow 2 = &1 + U pow 2`; `sqrt w pow 2 =
           w`]
           THEN
        EXPAND_TAC "U" THEN MP_TAC(SPEC `x:real` SIN_CIRCLE) THEN CONV_TAC
            REAL_RING;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_DIV_REFL;
          REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `Q = sqrt(&1 + w) * Re z` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN REWRITE_TAC[RE_DIV_CX; RE] THEN
      UNDISCH_TAC `&0 < sqrt(&1 + w)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPECL [`z:complex`; `m:num`] PAIR_RE_POW_REC) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:real` o check (is_forall o concl)) THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_1; complex_pow; RE_CX] THEN
    REWRITE_TAC[real_div] THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 * Re z * Re(z pow (m + 1)) = Re(z pow (m + 2)) + Re(z pow m)`;
      `Q = sqrt(&1 + w) * Re z`; `exp W + exp(--W) = &2 * Q`;
      `K (k + 2) W + K k W = (exp W + exp(--W)) * K (k + 1) (W:real)`] THEN
    CONV_TAC REAL_RING) in
  let PAIR_MODE_INDUCTION =
    prove
     (`!(D:num->num->complex) (Co:num->num->complex) (R:complex).
         (!k m. D (k + 2) (m + 1) + D k (m + 1) =
                R * (D (k + 1) (m + 2) + D (k + 1) m)) /\
         (!k. D (k + 2) 0 + D k 0 = Cx(&2) * R * D (k + 1) 1) /\
         (!k m. Co (k + 2) (m + 1) + Co k (m + 1) =
                R * (Co (k + 1) (m + 2) + Co (k + 1) m)) /\
         (!k. Co (k + 2) 0 + Co k 0 = Cx(&2) * R * Co (k + 1) 1) /\
         (!m. D 0 m = --(Co 0 m)) /\
         (!m. EVEN m ==> D 1 m = if m = 0 then Cx(&0) else --(Co 1 m)) /\
         (!k. R * Co (k + 1) (k + 2) = Co k (k + 1))
         ==> !k m. ODD(k + m) ==> D k m = if m < k then Cx(&0) else --(Co k m)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!k. (!m. ODD(k + m) ==> D k m = if m < k then Cx(&0) else --(Co k m)) /\
            (!m. ODD((k + 1) + m) ==>
                 D (k + 1) m = if m < k + 1 then Cx(&0) else --(Co (k + 1) m))`
       (fun th -> MESON_TAC[th]) THEN
      INDUCT_TAC THENL
       [REWRITE_TAC[ADD_CLAUSES; LT] THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        REWRITE_TAC[ARITH_RULE `m < 1 <=> m = 0`] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `ODD(1 + m)` THEN REWRITE_TAC[ODD_ADD; ARITH; NOT_ODD];
        ALL_TAC] THEN
      REWRITE_TAC[ADD1] THEN
      FIRST_X_ASSUM((fun th -> STRIP_ASSUME_TAC th THEN REWRITE_TAC[CONJUNCT2
          th]) o
                    check (is_conj o concl)) THEN
      REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
      X_GEN_TAC `m:num` THEN
      STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN REWRITE_TAC[ADD1] THENL
       [MP_TAC(SPEC `0` (ASSUME `!m. ODD(k + m) ==> D k m = if m < k then Cx(&0)
           else --(Co k m)`)) THEN
        MP_TAC(SPEC `1` (ASSUME `!m. ODD((k + 1) + m) ==> D (k + 1) m = if m < k
            + 1 then Cx(&0) else --(Co (k + 1) m)`)) THEN
        MP_TAC(SPEC `k:num` (ASSUME `!k. D (k + 2) 0 + D k 0 = Cx(&2) * R * D (k
            + 1) 1`)) THEN
        REWRITE_TAC[ADD_CLAUSES; ODD_ADD; ARITH] THEN
        ASM_CASES_TAC `ODD k` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `0 < k /\ 1 < k + 1 /\ 0 < k + 2` (fun th ->
            REWRITE_TAC[th]) THENL
         [UNDISCH_TAC `ODD k` THEN SPEC_TAC(`k:num`,`k:num`) THEN
          INDUCT_TAC THEN REWRITE_TAC[ODD] THEN ARITH_TAC; ALL_TAC] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_CASES_TAC `n = k:num` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MP_TAC(SPEC `k:num` (ASSUME `!k. (R:complex) * (Co:num->num->complex) (k
            + 1) (k + 2) = Co k (k + 1)`)) THEN
        MP_TAC(SPECL [`k:num`; `k:num`] (ASSUME `!k m. (Co:num->num->complex) (k
            + 2) (m + 1) + Co k (m + 1) = R * (Co (k + 1) (m + 2) + Co (k + 1)
                m)`)) THEN
        MP_TAC(SPECL [`k:num`; `k:num`] (ASSUME `!k m. (D:num->num->complex) (k
            + 2) (m + 1) + D k (m + 1) = R * (D (k + 1) (m + 2) + D (k + 1)
                m)`)) THEN
        MP_TAC(SPEC `k:num` (ASSUME `!m. ODD((k + 1) + m) ==> D (k + 1) m = if m
            < k + 1 then Cx(&0) else --(Co (k + 1) m)`)) THEN
        MP_TAC(SPEC `k + 2` (ASSUME `!m. ODD((k + 1) + m) ==> D (k + 1) m = if m
            < k + 1 then Cx(&0) else --(Co (k + 1) m)`)) THEN
        MP_TAC(SPEC `k + 1` (ASSUME `!m. ODD(k + m) ==> D k m = if m < k then
            Cx(&0) else --(Co k m)`)) THEN
        REWRITE_TAC[ARITH_RULE `~(k + 1 < k) /\ ~(k + 2 < k + 1) /\ k < k + 1 /\
            k + 1 < k + 2`] THEN
        REWRITE_TAC[ODD_ADD; ARITH] THEN
        ASM_CASES_TAC `ODD k` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN
            SUBST1_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(SPECL [`k:num`; `n:num`] (ASSUME `!k m. (Co:num->num->complex) (k +
          2) (m + 1) + Co k (m + 1) = R * (Co (k + 1) (m + 2) + Co (k + 1) m)`))
              THEN
      MP_TAC(SPECL [`k:num`; `n:num`] (ASSUME `!k m. (D:num->num->complex) (k +
          2) (m + 1) + D k (m + 1) = R * (D (k + 1) (m + 2) + D (k + 1) m)`))
              THEN
      MP_TAC(SPEC `n:num` (ASSUME `!m. ODD((k + 1) + m) ==> D (k + 1) m = if m <
          k + 1 then Cx(&0) else --(Co (k + 1) m)`)) THEN
      MP_TAC(SPEC `n + 2` (ASSUME `!m. ODD((k + 1) + m) ==> D (k + 1) m = if m <
          k + 1 then Cx(&0) else --(Co (k + 1) m)`)) THEN
      MP_TAC(SPEC `n + 1` (ASSUME `!m. ODD(k + m) ==> D k m = if m < k then
          Cx(&0) else --(Co k m)`)) THEN
      REWRITE_TAC[ODD_ADD; ARITH] THEN
        ASM_CASES_TAC `ODD k` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
        ASM_CASES_TAC `ODD n` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN
            SUBST1_TAC THEN
        REPEAT COND_CASES_TAC THEN
        TRY(CONV_TAC COMPLEX_RING) THEN TRY ASM_ARITH_TAC THEN
        (SUBGOAL_THEN `k = n + 1` SUBST_ALL_TAC THENL
          [ASM_ARITH_TAC; ALL_TAC] THEN
         RULE_ASSUM_TAC(REWRITE_RULE[ODD_ADD; ARITH]) THEN ASM_SMT_TAC[])) in
  let PAIR_MODE_CHEB_INTEGRABLE =
    let CX_RC1 = prove
     (`!(g:real^1->real) a. g real_continuous (at a) ==> (\p. Cx(g p))
         continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS; o_DEF])
    and RC1_COMP = prove
     (`!(h:real->real) (g:real^1->real) a.
         (!t. h real_continuous (atreal t)) /\ g real_continuous (at a)
         ==> (\p. h(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. (h:real->real)(g p)) = h o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL])
    and RE_RC1 = prove
     (`!(q:real^1->complex) a. q continuous (at a) ==> (\p. Re(q p))
         real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. Re(q p)) = Re o q` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN;
          REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT])
    and DROP_RC = prove
     (`!a:real^1. (\p. drop p) real_continuous (at a)`,
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
                  CONTINUOUS_AT_ID])
    and LOG_RC1 = prove
     (`!(g:real^1->real) a. g real_continuous (at a) /\ &0 < g a
         ==> (\p. log(g p)) real_continuous (at a)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\p:real^1. log((g:real^1->real) p)) = log o g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_COMPOSE THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL; REAL_CONTINUOUS_AT_LOG])
    and POS_LEMMA = prove
     (`!u. &0 < u + sqrt(&1 + u pow 2)`,
      GEN_TAC THEN MP_TAC(SPECL [`--u:real`; `&1 + (u:real) pow 2`]
          REAL_LT_RSQRT) THEN
      REAL_ARITH_TAC) in

    prove
     (`!(k:num) (m:num) (w:real).
         &0 < w
         ==> (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
             w)) / Cx(sqrt(&1 + w))) pow m) * sin(&k * drop th) /
                              sqrt(sin(drop th) pow 2 + w)))
             integrable_on interval[lift(&0),lift pi]`,
      REPEAT STRIP_TAC THEN TRY(REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL]) THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_TRAD] THEN
      REPEAT(FIRST
       [MATCH_MP_TAC CX_RC1;
        MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC CONTINUOUS_CONST;
        MATCH_ACCEPT_TAC DROP_RC;
        MATCH_ACCEPT_TAC (REWRITE_RULE[ETA_AX] DROP_RC);
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_NEG;
        MATCH_MP_TAC REAL_CONTINUOUS_ABS;
        MATCH_MP_TAC REAL_CONTINUOUS_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_POW;
        MATCH_MP_TAC RE_RC1;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_POW;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN REPEAT CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
        MATCH_MP_TAC LOG_RC1 THEN CONJ_TAC THENL
         [ALL_TAC; REWRITE_TAC[POS_LEMMA]];
        MATCH_MP_TAC RC1_COMP THEN CONJ_TAC THENL
         [FIRST(map MATCH_ACCEPT_TAC [REAL_CONTINUOUS_AT_EXP;
            REAL_CONTINUOUS_AT_SQRT; REAL_CONTINUOUS_AT_COS;
            REAL_CONTINUOUS_AT_SIN]) ORELSE FIRST_ASSUM MATCH_ACCEPT_TAC;
          ALL_TAC]]) THEN
      REWRITE_TAC[NETLIMIT_AT; CX_INJ; SQRT_EQ_0] THEN
      MP_TAC(SPEC `sin(drop y)` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC) in
  let PAIR_CHEB_MODE_INT_REC = prove
   (`!(w:real) (k:num) (m:num).
       &0 < w
       ==> integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow (m + 1)) * sin(&(k + 2) * drop th)
                     /
                         sqrt(sin(drop th) pow 2 + w))) +
           integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow (m + 1)) * sin(&k * drop th) /
                         sqrt(sin(drop th) pow 2 + w))) =
           Cx(sqrt(&1 + w)) *
           (integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow (m + 2)) * sin(&(k + 1) * drop th)
                     /
                         sqrt(sin(drop th) pow 2 + w))) +
            integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow m) * sin(&(k + 1) * drop th) /
                         sqrt(sin(drop th) pow 2 + w)))) /\
           integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow 0) * sin(&(k + 2) * drop th) /
                         sqrt(sin(drop th) pow 2 + w))) +
           integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow 0) * sin(&k * drop th) /
                         sqrt(sin(drop th) pow 2 + w))) =
           Cx(&2) * Cx(sqrt(&1 + w)) * integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                 w)) / Cx(sqrt(&1 + w))) pow 1) * sin(&(k + 1) * drop th) /
                         sqrt(sin(drop th) pow 2 + w)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD; PAIR_MODE_CHEB_INTEGRABLE;
                 GSYM INTEGRAL_COMPLEX_LMUL; INTEGRABLE_ADD;
                 INTEGRABLE_COMPLEX_LMUL] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `th:real^1` THEN
    REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; CX_INJ] THEN
    MP_TAC(SPECL [`w:real`; `drop th`; `k:num`; `m:num`] PAIR_CHEB_MODE_REC)
        THEN
    ASM_SIMP_TAC[]) in
  let PAIR_HYP_MODE_INT_REC = prove
   (`!(w:real) (K:num->real->real) (k:num) (m:num).
       &0 < w /\ (!n t. K n real_continuous (atreal t)) /\
       (!t. K (k + 2) t + K k t = (exp t + exp(--t)) * K (k + 1) t)
       ==> integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K (k + 2) (log(sqrt w * cos(drop x) + sqrt(&1 +
                 (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w
                     * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow (m + 1)) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) +
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K k (log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
                 cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w *
                     cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow (m + 1)) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
           Cx(sqrt(&1 + w)) *
           (integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K (k + 1) (log(sqrt w * cos(drop x) + sqrt(&1 +
                 (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w
                     * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow (m + 2)) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) +
            integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K (k + 1) (log(sqrt w * cos(drop x) + sqrt(&1 +
                 (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w
                     * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow m) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))) /\
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K (k + 2) (log(sqrt w * cos(drop x) + sqrt(&1 +
                 (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w
                     * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow 0) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) +
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K k (log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
                 cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w *
                     cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow 0) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
           Cx(&2) * Cx(sqrt(&1 + w)) * integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(K (k + 1) (log(sqrt w * cos(drop x) + sqrt(&1 +
                 (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 + (sqrt w
                     * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                         w))) pow 1) /
                        sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!(n:num) (p:num). (\x:real^1. Cx(K n (log(sqrt w * cos(drop x)
        + sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) * Re((complex(sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 +
                w))) pow p) / sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))
                    integrable_on interval(lift(&0),lift pi)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC(ISPEC `(K:num->real->real) n`
         PAIR_MODE_HYP_INTEGRABLE) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD;
                 GSYM INTEGRAL_COMPLEX_LMUL; INTEGRABLE_ADD;
                 INTEGRABLE_COMPLEX_LMUL] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:real^1` THEN
    REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; CX_INJ] THEN
    MP_TAC(SPECL [`w:real`; `drop x`; `K:num->real->real`; `k:num`; `m:num`]
      PAIR_HYP_MODE_REC) THEN
    ASM_SIMP_TAC[]) in
  prove
   (`!(w:real).
    &0 < w /\
    (!m. EVEN m ==>
       integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + w)) /
            Cx(sqrt(&1 + w))) pow m) * sin(&1 * drop th) /
                    sqrt(sin(drop th) pow 2 + w))) -
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(exp(--(&1 * abs(log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))))) * Re((complex(sqrt(&1 + (sqrt w *
                cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w)))
                    pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
       if m = 0 then Cx(&0) else --(integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&1 * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&1 * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) /\
    (!k. Cx(sqrt(&1 + w)) * integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&(k + 1) * log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))) + exp(--(&(k + 1) * log(sqrt w *
                cos(drop x) + sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2)
                    * Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w
                        * sin(drop x)) / Cx(sqrt(&1 + w))) pow (k + 2)) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&k * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&k * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow (k + 1)) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))
    ==> !(k:num) (m:num). ODD(k + m) ==>
        integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + w)) /
            Cx(sqrt(&1 + w))) pow m) * sin(&k * drop th) /
                    sqrt(sin(drop th) pow 2 + w))) -
        integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(exp(--(&k * abs(log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))))) * Re((complex(sqrt(&1 + (sqrt w *
                cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w)))
                    pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
        if m < k then Cx(&0) else --(integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&k * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&k * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\(k:num) (m:num). integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + w)) /
            Cx(sqrt(&1 + w))) pow m) * sin(&k * drop th) /
                    sqrt(sin(drop th) pow 2 + w))) -
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(exp(--(&k * abs(log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))))) * Re((complex(sqrt(&1 + (sqrt w *
                cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w)))
                    pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))`;
     `\(k:num) (m:num). integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&k * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&k * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))`;
     `Cx(sqrt(&1 + w))`] PAIR_MODE_INDUCTION) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [(MP_TAC(SPECL [`w:real`; `k:num`; `m:num`] PAIR_CHEB_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). exp(--(&n * abs t))`;
           `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). (exp(&n * t) + exp(--(&n *
           t))) / &2`; `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN CONV_TAC
           COMPLEX_RING);
      (MP_TAC(SPECL [`w:real`; `k:num`; `m:num`] PAIR_CHEB_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). exp(--(&n * abs t))`;
           `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). (exp(&n * t) + exp(--(&n *
           t))) / &2`; `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN CONV_TAC
           COMPLEX_RING);
      (MP_TAC(SPECL [`w:real`; `k:num`; `m:num`] PAIR_CHEB_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). exp(--(&n * abs t))`;
           `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). (exp(&n * t) + exp(--(&n *
           t))) / &2`; `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN CONV_TAC
           COMPLEX_RING);
      (MP_TAC(SPECL [`w:real`; `k:num`; `m:num`] PAIR_CHEB_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). exp(--(&n * abs t))`;
           `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       MP_TAC(ISPECL [`w:real`; `\(n:num) (t:real). (exp(&n * t) + exp(--(&n *
           t))) / &2`; `k:num`; `m:num`] PAIR_HYP_MODE_INT_REC) THEN
       REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN CONV_TAC
           COMPLEX_RING);
      (REWRITE_TAC[REAL_MUL_LZERO; REAL_NEG_0; REAL_EXP_0; SIN_0;
          REAL_MUL_RZERO;
                    real_div] THEN
       REWRITE_TAC[REAL_ARITH `(&1 + &1) * inv(&2) = &1`; GSYM COMPLEX_VEC_0;
                   INTEGRAL_0; VECTOR_SUB_LZERO])]);;

let PAIR_POLAR_POW = prove
 (`!(a:real) (n:num).
     Re(complex(cos a,sin a) pow n) = cos(&n * a) /\
     Im(complex(cos a,sin a) pow n) = sin(&n * a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_TRAD; CX_COS; CX_SIN; DEMOIVRE] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_COS; GSYM CX_SIN] THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let PAIR_FTC_CX = prove
 (`!(g:real->real) (f:real->real) (a:real) (b:real).
     a <= b /\
     (!t. t IN real_interval[a,b]
          ==> (g has_real_derivative f t) (atreal t within real_interval[a,b]))
     ==> ((\x:real^1. Cx(f(drop x))) has_integral Cx(g b - g a))
         (interval[lift a,lift b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `f:real->real`; `a:real`; `b:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[HAS_REAL_INTEGRAL] THEN
  DISCH_THEN(MP_TAC o ISPEC `\z:real^1. Cx(drop z)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let PAIR_PC_ANGLE =
  let PAIR_UNIT_ASN = prove
   (`!(c:real) (s:real).
       c pow 2 + s pow 2 = &1 /\ &0 < c
       ==> abs s < &1 /\ complex(c,s) = complex(cos(asn s),sin(asn s))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(s:real) < &1` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `abs(s:real) < &1 <=> abs s < abs(&1)`;
                  REAL_LT_SQUARE_ABS; REAL_POW_ONE] THEN
      MP_TAC(SPECL [`c:real`; `2`] REAL_POW_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `--(&1) <= (s:real) /\ s <= &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SIN_ASN; COS_ASN] THEN REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN
    SUBGOAL_THEN `&1 - (s:real) pow 2 = c pow 2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]]) in
  prove
   (`!(w:real) (y:real).
       &0 < w
       ==> complex(sqrt(&1 + (sqrt w * cos y) pow 2),sqrt w * sin y) /
           Cx(sqrt(&1 + w)) =
           complex(cos(asn(sqrt w * sin y / sqrt(&1 + w))),
                   sin(asn(sqrt w * sin y / sqrt(&1 + w)))) /\
           sqrt(&1 - (sqrt w * sin y / sqrt(&1 + w)) pow 2) =
           sqrt(&1 + (sqrt w * cos y) pow 2) / sqrt(&1 + w) /\
           abs(sqrt w * sin y / sqrt(&1 + w)) < &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sqrt(&1 + w) pow 2 = &1 + w /\ sqrt w pow 2 = w /\
      sqrt(&1 + (sqrt w * cos y) pow 2) pow 2 = &1 + (sqrt w * cos y) pow 2 /\
      &0 < sqrt(&1 + w) /\ &0 < sqrt(&1 + (sqrt w * cos y) pow 2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POW_2) THEN
      TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
      MP_TAC(SPEC `sqrt w * cos y` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`sqrt(&1 + (sqrt w * cos y) pow 2) / sqrt(&1 + w)`;
                  `sqrt w * sin y / sqrt(&1 + w)`] PAIR_UNIT_ASN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV] THEN REWRITE_TAC[REAL_POW_DIV] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_MUL; REAL_POW_DIV] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `y:real` SIN_CIRCLE) THEN UNDISCH_TAC `&0 < (w:real)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC th THEN SUBST1_TAC(SYM th))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE; IM] THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
      MP_TAC(SPEC `sqrt w * sin y / sqrt(&1 + w)` COS_ASN) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `Re` o check (fun th -> is_eq(concl th) &&
        type_of(lhand(concl th)) = `:complex`)) THEN
      REWRITE_TAC[RE] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC]);;

let PAIR_MODE_EDGE =
  let PAIR_EDGE_DERIV = prove
   (`!(w:real) (k:num) (y:real).
     &0 < w
     ==> ((\y. (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
         pow 2))) - exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w *
             cos y) pow 2))))) / &2 * sin(&(k + 1) * asn(sqrt w * sin y /
                 sqrt(&1 + w))) / &(k + 1)) has_real_derivative
       ((exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
           - exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
               pow 2))))) / &2 * (sqrt w * cos y) * cos(&(k + 1) * asn(sqrt w *
                   sin y / sqrt(&1 + w))) -
        (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
            + exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
                pow 2))))) / &2 * (sqrt w * sin y) * sin(&(k + 1) * asn(sqrt w *
                    sin y / sqrt(&1 + w)))) /
       sqrt(&1 + (sqrt w * cos y) pow 2)) (atreal y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 < sqrt(&1 + w) /\ &0 < sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < &1 + (sqrt w * cos y) pow 2 /\ &0 < (&(k + 1):real)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < k + 1`] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
      MP_TAC(SPEC `sqrt w * cos y` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`--(sqrt w * cos y):real`; `&1 + (sqrt w * cos y) pow 2`]
        REAL_LT_RSQRT) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_PC_ANGLE) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV
     `((\y. (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow
         2))) - exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos
             y) pow 2))))) / &2 * sin(&(k + 1) * asn(sqrt w * sin y / sqrt(&1 +
                 w))) / &(k + 1)) has_real_derivative f') (atreal y)`)) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 - 1 = 1`; REAL_POW_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_lt" (concl
        th) &&
      lhand(concl th) = `&0:real`))) THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_EDGE_POINT = prove
   (`!(w:real) (k:num) (y:real).
     &0 < w
     ==> sqrt(&1 + w) * ((exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w
         * cos y) pow 2))) + exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 +
             (sqrt w * cos y) pow 2))))) / &2 * cos(&(k + 2) * asn(sqrt w * sin
                 y / sqrt(&1 + w))) / sqrt(&1 + (sqrt w * cos y) pow 2)) =
       (exp(&k * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2))) +
           exp(--(&k * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow
               2))))) / &2 * cos(&(k + 1) * asn(sqrt w * sin y / sqrt(&1 + w)))
                   / sqrt(&1 + (sqrt w * cos y) pow 2) +
       ((exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
           - exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
               pow 2))))) / &2 * (sqrt w * cos y) * cos(&(k + 1) * asn(sqrt w *
                   sin y / sqrt(&1 + w))) -
        (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
            + exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
                pow 2))))) / &2 * (sqrt w * sin y) * sin(&(k + 1) * asn(sqrt w *
                    sin y / sqrt(&1 + w)))) /
       sqrt(&1 + (sqrt w * cos y) pow 2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 < sqrt(&1 + w) /\ &0 < sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < &1 + (sqrt w * cos y) pow 2 /\ &0 < (&(k + 1):real)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < k + 1`] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
      MP_TAC(SPEC `sqrt w * cos y` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`--(sqrt w * cos y):real`; `&1 + (sqrt w * cos y) pow 2`]
        REAL_LT_RSQRT) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_PC_ANGLE) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE; IM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cos(&(k + 2) * asn(sqrt w * sin y / sqrt(&1 + w))) =
      cos(&(k + 1) * asn(sqrt w * sin y / sqrt(&1 + w))) * cos(asn(sqrt w * sin
          y / sqrt(&1 + w))) - sin(&(k + 1) * asn(sqrt w * sin y / sqrt(&1 +
              w))) * sin(asn(sqrt w * sin y / sqrt(&1 + w)))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COS_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
        pow 2))) = exp(&k * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow
            2))) * (sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2))`
                SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; REAL_MUL_LID;
         REAL_EXP_ADD] THEN
      ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th -> rand(concl
        th) = `cos(asn(sqrt w * sin y / sqrt(&1 + w)))`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th -> rand(concl
        th) = `sin(asn(sqrt w * sin y / sqrt(&1 + w)))`)) THEN
    MP_TAC(SPEC `&k * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2))`
        REAL_EXP_POS_LT) THEN
    SUBGOAL_THEN `sqrt(&1 + (sqrt w * cos y) pow 2) pow 2 = &1 + (sqrt w * cos
        y) pow 2` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_lt" (concl
        th) &&
      lhand(concl th) = `&0:real`))) THEN
    CONV_TAC REAL_FIELD) in
  prove
   (`!(w:real).
    &0 < w
    ==> !k. Cx(sqrt(&1 + w)) * integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&(k + 1) * log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))) + exp(--(&(k + 1) * log(sqrt w *
                cos(drop x) + sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2)
                    * Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w
                        * sin(drop x)) / Cx(sqrt(&1 + w))) pow (k + 2)) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&k * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&k * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow (k + 1)) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))`,
    GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[INTEGRAL_OPEN_INTERVAL]
        THEN
    MP_TAC(ISPECL [`\y:real. (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 +
        (sqrt w * cos y) pow 2))) - exp(--(&(k + 1) * log(sqrt w * cos y +
            sqrt(&1 + (sqrt w * cos y) pow 2))))) / &2 * sin(&(k + 1) * asn(sqrt
                w * sin y / sqrt(&1 + w))) / &(k + 1)`;
      `\y:real. ((exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
          pow 2))) - exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w *
              cos y) pow 2))))) / &2 * (sqrt w * cos y) * cos(&(k + 1) *
                  asn(sqrt w * sin y / sqrt(&1 + w))) -
        (exp(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
            + exp(--(&(k + 1) * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y)
                pow 2))))) / &2 * (sqrt w * sin y) * sin(&(k + 1) * asn(sqrt w *
                    sin y / sqrt(&1 + w)))) /
       sqrt(&1 + (sqrt w * cos y) pow 2)`; `&0:real`; `pi`] PAIR_FTC_CX) THEN
    REWRITE_TAC[PI_POS_LE] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      ASM_SIMP_TAC[PAIR_EDGE_DERIV]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONV_RULE(RATOR_CONV(RAND_CONV(REWRITE_CONV
     [SIN_PI; SIN_0; REAL_MUL_RZERO; REAL_MUL_LZERO; real_div; ASN_0;
      REAL_SUB_REFL])))) THEN
    MP_TAC(ISPECL [`\t:real. (exp(&(k + 1) * t) + exp(--(&(k + 1) * t))) / &2`;
        `k + 2`; `w:real`] PAIR_MODE_HYP_INTEGRABLE) THEN
    REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL] THEN
        ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
    DISCH_THEN(MP_TAC o ISPEC `Cx(sqrt(&1 + w))` o MATCH_MP
        HAS_INTEGRAL_COMPLEX_LMUL) THEN
    FIRST_X_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_SUB o C
        CONJ th)) THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; COMPLEX_SUB_RZERO] THEN
    ASM_SIMP_TAC[PAIR_PC_ANGLE; PAIR_POLAR_POW; PAIR_EDGE_POINT;
                 REAL_ARITH `!a b:real. (a + b) - b = a`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE));;

let PAIR_MODE_BASE1 =
  let PAIR_UNIT_ACS = prove
   (`!(c:real) (s:real).
       c pow 2 + s pow 2 = &1 /\ &0 < s
       ==> abs c < &1 /\ complex(c,s) = complex(cos(acs c),sin(acs c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(c:real) < &1` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `abs(c:real) < &1 <=> abs c < abs(&1)`;
                  REAL_LT_SQUARE_ABS; REAL_POW_ONE] THEN
      MP_TAC(SPECL [`s:real`; `2`] REAL_POW_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `--(&1) <= (c:real) /\ c <= &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SIN_ACS; COS_ACS] THEN REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN
    SUBGOAL_THEN `&1 - (c:real) pow 2 = s pow 2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]]) in
  let PAIR_EK_ANGLE = prove
   (`!(w:real) (t:real).
       &0 < w
       ==> complex(cos t,sqrt(sin t pow 2 + w)) / Cx(sqrt(&1 + w)) =
           complex(cos(acs(cos t / sqrt(&1 + w))),sin(acs(cos t / sqrt(&1 +
               w)))) /\
           sqrt(&1 - (cos t / sqrt(&1 + w)) pow 2) =
           sqrt(sin t pow 2 + w) / sqrt(&1 + w) /\
           abs(cos t / sqrt(&1 + w)) < &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sqrt(&1 + w) pow 2 = &1 + w /\
      sqrt(sin t pow 2 + w) pow 2 = sin t pow 2 + w /\
      &0 < sqrt(&1 + w) /\ &0 < sqrt(sin t pow 2 + w)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POW_2) THEN
      TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
      MP_TAC(SPEC `sin t` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`cos t / sqrt(&1 + w)`;
                  `sqrt(sin t pow 2 + w) / sqrt(&1 + w)`] PAIR_UNIT_ACS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV] THEN REWRITE_TAC[REAL_POW_DIV] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN UNDISCH_TAC `&0 < (w:real)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC th THEN SUBST1_TAC(SYM th))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE; IM];
      MP_TAC(SPEC `cos t / sqrt(&1 + w)` SIN_ACS) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `Im` o check (fun th -> is_eq(concl th) &&
        type_of(lhand(concl th)) = `:complex`)) THEN
      REWRITE_TAC[IM] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC]) in
  let PAIR_ANGLE_DERIVS = prove
   (`!(w:real) (y:real).
       &0 < w
       ==> ((\y. asn(sqrt w * sin y / sqrt(&1 + w))) has_real_derivative
            (sqrt w * cos y / sqrt(&1 + (sqrt w * cos y) pow 2))) (atreal y) /\
           ((\y. acs(cos y / sqrt(&1 + w))) has_real_derivative
            (sin y / sqrt(sin y pow 2 + w))) (atreal y) /\
           ((\y. log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
            has_real_derivative
            (--(sqrt w * sin y) / sqrt(&1 + (sqrt w * cos y) pow 2))) (atreal
                y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 < sqrt(&1 + w) /\ &0 < sqrt(sin y pow 2 + w) /\
      &0 < sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2) /\
      &0 < &1 + (sqrt w * cos y) pow 2`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POS_LT) THEN
      MP_TAC(SPEC `sin y` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `sqrt w * cos y` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`--(sqrt w * cos y):real`; `&1 + (sqrt w * cos y) pow 2`]
        REAL_LT_RSQRT) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_PC_ANGLE) THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_EK_ANGLE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\y. asn(sqrt w * sin y / sqrt(&1 + w))) has_real_derivative f')
        (atreal y)`));
      MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\y. acs(cos y / sqrt(&1 + w))) has_real_derivative f') (atreal y)`));
      MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\y. log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2)))
         has_real_derivative f') (atreal y)`))] THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 - 1 = 1`; REAL_POW_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_lt" (concl
        th) &&
      lhand(concl th) = `&0:real`))) THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_ANGLE_PRIM = prove
   (`!(w:real) (m:num) (y:real).
     &0 < w
     ==> ((\y. (if m = 0 then asn(sqrt w * sin y / sqrt(&1 + w)) else sin(&m *
         asn(sqrt w * sin y / sqrt(&1 + w))) / &m)) has_real_derivative
          cos(&m * asn(sqrt w * sin y / sqrt(&1 + w))) * (sqrt w * cos y /
              sqrt(&1 + (sqrt w * cos y) pow 2))) (atreal y) /\
         ((\y. (if m = 0 then acs(cos y / sqrt(&1 + w)) else sin(&m * acs(cos y
             / sqrt(&1 + w))) / &m)) has_real_derivative
          cos(&m * acs(cos y / sqrt(&1 + w))) * (sin y / sqrt(sin y pow 2 + w)))
              (atreal y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 < sqrt(&1 + w) /\ &0 < sqrt(sin y pow 2 + w) /\
      &0 < sqrt(&1 + (sqrt w * cos y) pow 2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `sin y` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `sqrt w * cos y` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_ANGLE_DERIVS) THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_PC_ANGLE) THEN
    MP_TAC(SPECL [`w:real`; `y:real`] PAIR_EK_ANGLE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `m = 0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; COS_0; REAL_MUL_LID; ETA_AX] THEN
    SUBGOAL_THEN `&0 < (&m:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\y. sin(&m * asn(sqrt w * sin y / sqrt(&1 + w))) / &m)
           has_real_derivative f') (atreal y)`));
      MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\y. sin(&m * acs(cos y / sqrt(&1 + w))) / &m) has_real_derivative f')
           (atreal y)`))] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_lt" (concl
        th) &&
      lhand(concl th) = `&0:real`))) THEN
    CONV_TAC REAL_FIELD) in
  let PAIR_KER1 = prove
   (`!(w:real) (y:real).
       &0 < w
       ==> (exp(&1 * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow 2))) +
            exp(--(&1 * log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow
                2))))) / &2 =
           sqrt(&1 + (sqrt w * cos y) pow 2) /\
           exp(--(&1 * abs(log(sqrt w * cos y + sqrt(&1 + (sqrt w * cos y) pow
               2))))) =
           sqrt(&1 + (sqrt w * cos y) pow 2) - abs(sqrt w * cos y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SPEC_TAC(`sqrt w * cos y`,`u:real`) THEN GEN_TAC THEN
    SUBGOAL_THEN
     `&0 < sqrt(&1 + u pow 2) /\ sqrt(&1 + u pow 2) pow 2 = &1 + u pow 2 /\
      &1 <= sqrt(&1 + u pow 2) /\ u < sqrt(&1 + u pow 2) /\ --u < sqrt(&1 + u
          pow 2)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2; MATCH_MP_TAC
           REAL_LE_RSQRT;
        MATCH_MP_TAC REAL_LT_RSQRT; MATCH_MP_TAC REAL_LT_RSQRT] THEN
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < u + sqrt(&1 + u pow 2) /\ &0 < sqrt(&1 + u pow 2) - u`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_EXP_NEG] THEN ASM_SIMP_TAC[EXP_LOG] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `sqrt(&1 + u pow 2) pow 2 = &1 + u pow 2` THEN
      UNDISCH_TAC `&0 < u + sqrt(&1 + u pow 2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= (u:real)` THENL
     [SUBGOAL_THEN `abs(log(u + sqrt(&1 + u pow 2))) = log(u + sqrt(&1 + u pow
         2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC LOG_POS THEN
           ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[EXP_LOG; REAL_ARITH `&0 <= (u:real) ==> abs u = u`] THEN
      UNDISCH_TAC `sqrt(&1 + u pow 2) pow 2 = &1 + u pow 2` THEN
      UNDISCH_TAC `&0 < u + sqrt(&1 + u pow 2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `log(u + sqrt(&1 + u pow 2)) = --log(sqrt(&1 + u pow 2) - u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM LOG_INV] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `sqrt(&1 + u pow 2) pow 2 = &1 + u pow 2` THEN
      UNDISCH_TAC `&0 < sqrt(&1 + u pow 2) - u` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(--log(sqrt(&1 + u pow 2) - u)) = log(sqrt(&1 + u pow 2) -
        u)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_REFL] THEN MATCH_MP_TAC LOG_POS THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_ARITH `~(&0 <= (u:real)) ==> abs u = --u`] THEN
    UNDISCH_TAC `sqrt(&1 + u pow 2) pow 2 = &1 + u pow 2` THEN
    UNDISCH_TAC `&0 < sqrt(&1 + u pow 2) - u` THEN CONV_TAC REAL_FIELD) in
  let PAIR_MODE_HDIFF1 = prove
   (`!(w:real).
    &0 < w
    ==> !m. integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&1 * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&1 * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) -
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(exp(--(&1 * abs(log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))))) * Re((complex(sqrt(&1 + (sqrt w *
                cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w)))
                    pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
       Cx(&2 * (if m = 0 then asn(sqrt w * sin (pi / &2) / sqrt(&1 + w)) else
           sin(&m * asn(sqrt w * sin (pi / &2) / sqrt(&1 + w))) / &m))`,
    GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[INTEGRAL_OPEN_INTERVAL]
        THEN
    MP_TAC(ISPECL [`\t:real. (if m = 0 then asn(sqrt w * sin t / sqrt(&1 + w))
        else sin(&m * asn(sqrt w * sin t / sqrt(&1 + w))) / &m)`; `\t:real.
            cos(&m * asn(sqrt w * sin t / sqrt(&1 + w))) * (sqrt w * cos t /
                sqrt(&1 + (sqrt w * cos t) pow 2))`; `&0:real`; `pi / &2`]
      PAIR_FTC_CX) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      ASM_SIMP_TAC[PAIR_ANGLE_PRIM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:real^1. Cx(abs(sqrt w * cos(drop x)) * cos(&m
        * asn(sqrt w * sin (drop x) / sqrt(&1 + w))) / sqrt(&1 + (sqrt w * cos
            (drop x)) pow 2))` o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] HAS_INTEGRAL_EQ)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; CX_INJ] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `drop x` COS_POS_PI_LE) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `abs(sqrt w * cos(drop x)) = sqrt w * cos(drop x)` SUBST1_TAC
          THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE];
        REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`\t:real. --((if m = 0 then asn(sqrt w * sin t / sqrt(&1 +
        w)) else sin(&m * asn(sqrt w * sin t / sqrt(&1 + w))) / &m))`; `\t:real.
            --(cos(&m * asn(sqrt w * sin t / sqrt(&1 + w))) * (sqrt w * cos t /
                sqrt(&1 + (sqrt w * cos t) pow 2)))`; `pi / &2`; `pi`]
      PAIR_FTC_CX) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_SIMP_TAC[PAIR_ANGLE_PRIM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:real^1. Cx(abs(sqrt w * cos(drop x)) * cos(&m
        * asn(sqrt w * sin (drop x) / sqrt(&1 + w))) / sqrt(&1 + (sqrt w * cos
            (drop x)) pow 2))` o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] HAS_INTEGRAL_EQ)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; CX_INJ] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `drop x - pi` COS_POS_PI_LE) THEN
      REWRITE_TAC[COS_SUB; COS_PI; SIN_PI] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `abs(sqrt w * cos(drop x)) = --(sqrt w * cos(drop x))`
          SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `abs(a:real) = --a <=> a <= &0`] THEN
        REWRITE_TAC[REAL_ARITH `(a:real) * b <= &0 <=> &0 <= a * --b`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE]
            THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. Cx(abs(sqrt w * cos(drop x)) * cos(&m * asn(sqrt
        w * sin (drop x) / sqrt(&1 + w))) / sqrt(&1 + (sqrt w * cos (drop x))
            pow 2))`; `Cx((if m = 0 then asn(sqrt w * sin (pi / &2) / sqrt(&1 +
                w)) else sin(&m * asn(sqrt w * sin (pi / &2) / sqrt(&1 + w))) /
                    &m) - (if m = 0 then asn(sqrt w * sin (&0) / sqrt(&1 + w))
                        else sin(&m * asn(sqrt w * sin (&0) / sqrt(&1 + w))) /
                            &m))`; `Cx(--((if m = 0 then asn(sqrt w * sin pi /
                                sqrt(&1 + w)) else sin(&m * asn(sqrt w * sin pi
                                    / sqrt(&1 + w))) / &m)) - --((if m = 0 then
                                        asn(sqrt w * sin (pi / &2) / sqrt(&1 +
                                            w)) else sin(&m * asn(sqrt w * sin
                                                (pi / &2) / sqrt(&1 + w))) /
                                                    &m)))`;
                   `lift(&0)`; `lift pi`; `lift(pi / &2)`] HAS_INTEGRAL_COMBINE)
                       THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    ANTS_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    MP_TAC(ISPECL [`\t:real. (exp(&1 * t) + exp(--(&1 * t))) / &2`; `m:num`;
        `w:real`] PAIR_MODE_HYP_INTEGRABLE) THEN
    MP_TAC(ISPECL [`\t:real. exp(--(&1 * abs t))`; `m:num`; `w:real`]
        PAIR_MODE_HYP_INTEGRABLE) THEN
    REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL] THEN
        ASM_REWRITE_TAC[PAIR_MODE_KERNELS] THEN
    REPEAT DISCH_TAC THEN ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN
    TRANS_TAC EQ_TRANS `integral (interval[lift(&0),lift pi]) (\x:real^1.
        Cx(abs(sqrt w * cos(drop x)) * cos(&m * asn(sqrt w * sin (drop x) /
            sqrt(&1 + w))) / sqrt(&1 + (sqrt w * cos (drop x)) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM CX_SUB; CX_INJ] THEN
      ASM_SIMP_TAC[PAIR_KER1; PAIR_PC_ANGLE; PAIR_POLAR_POW] THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SIN_0; SIN_PI; real_div;
          REAL_MUL_LZERO; REAL_MUL_RZERO; ASN_0; COND_ID] THEN
      REWRITE_TAC[GSYM CX_ADD; CX_INJ] THEN REAL_ARITH_TAC]) in
  let PAIR_MODE_C1 = prove
   (`!(w:real).
    &0 < w
    ==> !m. integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + w)) /
            Cx(sqrt(&1 + w))) pow m) * sin(&1 * drop th) /
                    sqrt(sin(drop th) pow 2 + w))) =
       Cx((if m = 0 then acs(cos pi / sqrt(&1 + w)) else sin(&m * acs(cos pi /
           sqrt(&1 + w))) / &m) - (if m = 0 then acs(cos (&0) / sqrt(&1 + w))
               else sin(&m * acs(cos (&0) / sqrt(&1 + w))) / &m))`,
    GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`\t:real. (if m = 0 then acs(cos t / sqrt(&1 + w)) else
        sin(&m * acs(cos t / sqrt(&1 + w))) / &m)`; `\t:real. cos(&m * acs(cos t
            / sqrt(&1 + w))) * (sin t / sqrt(sin t pow 2 + w))`; `&0:real`;
                `pi`]
                PAIR_FTC_CX) THEN
    REWRITE_TAC[PI_POS_LE] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      ASM_SIMP_TAC[PAIR_ANGLE_PRIM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    ASM_SIMP_TAC[PAIR_EK_ANGLE; PAIR_POLAR_POW; REAL_MUL_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])) in
  let PAIR_ACS_ASN_EDGE = prove
   (`!(w:real). &0 < w
       ==> acs(&1 / sqrt(&1 + w)) = asn(sqrt w * &1 / sqrt(&1 + w)) /\
           abs(&1 / sqrt(&1 + w)) <= &1`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(&1 + w) /\ sqrt(&1 + w) pow 2 = &1 + w /\
                  sqrt w pow 2 = w /\ &0 <= sqrt w /\ sqrt w <= sqrt(&1 + w) /\
                  &1 <= sqrt(&1 + w)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2; MATCH_MP_TAC
           SQRT_POW_2;
        MATCH_MP_TAC SQRT_POS_LE; MATCH_MP_TAC SQRT_MONO_LE;
        MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW_ONE]] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_ARITH `(a:real) * &1 / b = a / b`] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
                       ASM_REAL_ARITH_TAC]
                       THEN
    MP_TAC(SPEC `sqrt w / sqrt(&1 + w)` ASN_ACS_SQRT_POS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
         ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_UNIQUE THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS; REAL_POW_DIV] THEN
    ASM_REWRITE_TAC[REAL_POW_ONE] THEN UNDISCH_TAC `&0 < (w:real)` THEN CONV_TAC
        REAL_FIELD) in
  let PAIR_MODE_HCO10 = prove
   (`!(w:real). &0 < w
       ==> integral (interval(lift(&0),lift pi))
            (\x:real^1. Cx(((exp(&1 * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt
                w * cos(drop x)) pow 2))) +
                   exp(--(&1 * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
                       cos(drop x)) pow 2))))) / &2) *
               Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                   sin(drop x)) / Cx(sqrt(&1 + w))) pow 0) /
               sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) = Cx pi`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[INTEGRAL_OPEN_INTERVAL] THEN
    TRANS_TAC EQ_TRANS `integral (interval[lift(&0),lift pi]) (\x:real^1.
        Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[PAIR_KER1; complex_pow; RE_CX; REAL_MUL_RID; CX_INJ] THEN
      SUBGOAL_THEN `&0 < sqrt(&1 + (sqrt w * cos(drop x)) pow 2)` MP_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `sqrt w * cos(drop x)`
           REAL_LE_POW_2) THEN
        REAL_ARITH_TAC;
        CONV_TAC REAL_FIELD];
      MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      MP_TAC(ISPECL [`\t:real. t`; `\t:real. (&1:real)`; `&0:real`; `pi`]
          PAIR_FTC_CX) THEN
      REWRITE_TAC[PI_POS_LE; REAL_SUB_RZERO; HAS_REAL_DERIVATIVE_ID]]) in
  prove
   (`!(w:real).
    &0 < w ==>
    (!m. EVEN m ==>
       integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 + w)) /
            Cx(sqrt(&1 + w))) pow m) * sin(&1 * drop th) /
                    sqrt(sin(drop th) pow 2 + w))) -
       integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(exp(--(&1 * abs(log(sqrt w * cos(drop x) + sqrt(&1 +
            (sqrt w * cos(drop x)) pow 2))))) * Re((complex(sqrt(&1 + (sqrt w *
                cos(drop x)) pow 2),sqrt w * sin(drop x)) / Cx(sqrt(&1 + w)))
                    pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2))) =
       if m = 0 then Cx(&0) else --(integral (interval(lift(&0),lift pi))
        (\x:real^1. Cx(((exp(&1 * log(sqrt w * cos(drop x) + sqrt(&1 + (sqrt w *
            cos(drop x)) pow 2))) + exp(--(&1 * log(sqrt w * cos(drop x) +
                sqrt(&1 + (sqrt w * cos(drop x)) pow 2))))) / &2) *
                    Re((complex(sqrt(&1 + (sqrt w * cos(drop x)) pow 2),sqrt w *
                        sin(drop x)) / Cx(sqrt(&1 + w))) pow m) /
                   sqrt(&1 + (sqrt w * cos(drop x)) pow 2)))))`,
    GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `m:num` (MATCH_MP PAIR_MODE_HDIFF1 (ASSUME `&0 < (w:real)`)))
        THEN
    MP_TAC(SPEC `m:num` (MATCH_MP PAIR_MODE_C1 (ASSUME `&0 < (w:real)`))) THEN
    MP_TAC(MATCH_MP PAIR_MODE_HCO10 (ASSUME `&0 < (w:real)`)) THEN
    MP_TAC(MATCH_MP PAIR_ACS_ASN_EDGE (ASSUME `&0 < (w:real)`)) THEN
    REWRITE_TAC[COS_PI; COS_0; SIN_PI2; REAL_ARITH `!x. --(&1) / x = --(&1 /
        x)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `acs(--(&1 / sqrt(&1 + w))) = pi - acs(&1 / sqrt(&1 + w))`
    SUBST1_TAC THENL [MATCH_MP_TAC ACS_NEG THEN ASM_REAL_ARITH_TAC; ALL_TAC]
        THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `b = asn(sqrt w * &1 / sqrt(&1 + w))` THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[CX_SUB; CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `sin(&m * (pi - b)) = --sin(&m * b)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_SUB_LDISTRIB; SIN_SUB; SIN_NPI; COS_NPI] THEN
      ASM_REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `!a b:real. --a / b = --(a / b)`; CX_SUB; CX_MUL;
        CX_NEG] THEN
    CONV_TAC COMPLEX_RING);;

(* For f smooth with compact support and of SO(2) bi-weight m, the           *)
(* discrete-series pairing of the split and elliptic transforms of f is 0    *)
(* at every r > 0 and every j with m + 2 <= j, or 2 <= j and j + m odd.      *)

let DISCRETE_SERIES_PAIRING_ENTRY_SLICE_EQ_ZERO_OF_WEIGHT =
  let PAIR_MODE_IDENTITY_OF_CLAIM = prove
   (`!(m:num) (j:num) (v:real^1).
       m + 2 <= j /\ EVEN(j + m) /\ &0 < drop v /\
    (!m. EVEN m ==>
          integral (interval[lift(&0),lift pi])
           (\th:real^1. Cx(Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
               drop v)) / Cx(sqrt(&1 + drop v))) pow m) * sin(&1 * drop th) /
                       sqrt(sin(drop th) pow 2 + drop v))) -
          integral (interval(lift(&0),lift pi))
           (\x:real^1. Cx(exp(--(&1 * abs(log(sqrt(drop v) * cos(drop x) +
               sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))) *
                   Re((complex(sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                       2),sqrt(drop v) * sin(drop x)) / Cx(sqrt(&1 + drop v)))
                           pow m) /
                      sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))) =
          if m = 0 then Cx(&0) else --(integral (interval(lift(&0),lift pi))
           (\x:real^1. Cx(((exp(&1 * log(sqrt(drop v) * cos(drop x) + sqrt(&1 +
               (sqrt(drop v) * cos(drop x)) pow 2))) + exp(--(&1 * log(sqrt(drop
                   v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                       2))))) / &2) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                           cos(drop x)) pow 2),sqrt(drop v) * sin(drop x)) /
                               Cx(sqrt(&1 + drop v))) pow m) /
                      sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))) /\
       (!k. Cx(sqrt(&1 + drop v)) * integral (interval(lift(&0),lift pi))
           (\x:real^1. Cx(((exp(&(k + 1) * log(sqrt(drop v) * cos(drop x) +
               sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))) + exp(--(&(k + 1)
                   * log(sqrt(drop v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) *
                       cos(drop x)) pow 2))))) / &2) * Re((complex(sqrt(&1 +
                           (sqrt(drop v) * cos(drop x)) pow 2),sqrt(drop v) *
                               sin(drop x)) / Cx(sqrt(&1 + drop v))) pow (k +
                                   2)) /
                      sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))) =
          integral (interval(lift(&0),lift pi))
           (\x:real^1. Cx(((exp(&k * log(sqrt(drop v) * cos(drop x) + sqrt(&1 +
               (sqrt(drop v) * cos(drop x)) pow 2))) + exp(--(&k * log(sqrt(drop
                   v) * cos(drop x) + sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                       2))))) / &2) * Re((complex(sqrt(&1 + (sqrt(drop v) *
                           cos(drop x)) pow 2),sqrt(drop v) * sin(drop x)) /
                               Cx(sqrt(&1 + drop v))) pow (k + 1)) /
                      sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))
       ==> integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx((sin(drop th) *
                            Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                                drop v)) / Cx(sqrt(&1 + drop v))) pow m) /
                            sqrt(sin(drop th) pow 2 + drop v)) *
                           (sin((&j - &1) * drop th) / sin(drop th)))) =
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(exp(--((&j - &1) * abs(log(sqrt(drop v) * cos(drop
                 x) + sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))) *
                          Re((complex(sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                              2), sqrt(drop v) * sin(drop x)) / Cx(sqrt(&1 +
                                  drop v))) pow m) /
                          sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= j /\ m < j - 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUB] THEN
    MP_TAC(SPEC `drop v` PAIR_MODE_CLAIM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`j - 1`; `m:num`]) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `EVEN(j + m)` THEN
      SUBGOAL_THEN `j + m = SUC((j - 1) + m)` SUBST1_TAC THENL
       [UNDISCH_TAC `m + 2 <= j` THEN ARITH_TAC; REWRITE_TAC[EVEN; NOT_EVEN]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `th:real^1` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `sin(drop th) = &0` THENL
     [SUBGOAL_THEN `drop th = &0 \/ drop th = pi` STRIP_ASSUME_TAC THENL
       [MP_TAC(SPEC `drop th` SIN_POS_PI) THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_MUL_RZERO; SIN_0; SIN_PI; SIN_NPI; real_div;
                        REAL_MUL_LZERO; REAL_INV_0];
        ASM_REWRITE_TAC[REAL_MUL_RZERO; SIN_0; SIN_PI; SIN_NPI; real_div;
                        REAL_MUL_LZERO; REAL_INV_0]];
      UNDISCH_TAC `~(sin(drop th) = &0)` THEN CONV_TAC REAL_FIELD]) in
  let PAIR_MODE_IDENTITY = prove
   (`!(m:num) (j:num) (v:real^1).
       m + 2 <= j /\ EVEN(j + m) /\ &0 < drop v
       ==> integral (interval[lift(&0),lift pi])
             (\th:real^1. Cx((sin(drop th) *
                            Re((complex(cos(drop th),sqrt(sin(drop th) pow 2 +
                                drop v)) / Cx(sqrt(&1 + drop v))) pow m) /
                            sqrt(sin(drop th) pow 2 + drop v)) *
                           (sin((&j - &1) * drop th) / sin(drop th)))) =
           integral (interval(lift(&0),lift pi))
             (\x:real^1. Cx(exp(--((&j - &1) * abs(log(sqrt(drop v) * cos(drop
                 x) + sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2))))) *
                          Re((complex(sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow
                              2), sqrt(drop v) * sin(drop x)) / Cx(sqrt(&1 +
                                  drop v))) pow m) /
                          sqrt(&1 + (sqrt(drop v) * cos(drop x)) pow 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PAIR_MODE_IDENTITY_OF_CLAIM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ACCEPT_TAC(MATCH_MP PAIR_MODE_BASE1 (ASSUME `&0 < drop v`));
      ACCEPT_TAC(MATCH_MP PAIR_MODE_EDGE (ASSUME `&0 < drop v`))]) in
  let PAIR_PAIRING_EVEN_ZERO = prove
   (`!(m:num) (f:real^2^2->complex) (j:num) (r:real).
         smooth_compact_gl2r f /\ so2_bi_weight m f /\ m + 2 <= j /\
         EVEN(j + m) /\ &0 < r
         ==> discrete_series_pairing j (split_transform f) (elliptic_transform
             f) r =
             Cx(&0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[discrete_series_pairing; COMPLEX_SUB_0]
        THEN
    MP_TAC(BETA_RULE(ISPECL [`m:num`; `f:real^2^2->complex`; `j:num`; `r:real`;
      `\s:real. exp(--((&j - &1) * s))`] PAIR_ELLIPTIC_SPLIT_KERNEL_EQ)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        GEN_TAC THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
        REAL_DIFFERENTIABLE_TAC;
        REPEAT STRIP_TAC THEN MATCH_MP_TAC PAIR_MODE_IDENTITY THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let PAIR_PAIRING_ODD_ZERO = prove
   (`!(m:num) (f:real^2^2->complex) (j:num) (r:real).
       smooth_compact_gl2r f /\ so2_bi_weight m f /\ 1 <= j /\ ~EVEN(j + m) /\
       &0 < r
       ==> discrete_series_pairing j (split_transform f) (elliptic_transform f)
           r =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[discrete_series_pairing] THEN
    SUBGOAL_THEN
     `!t:real^1.
        split_transform f (r * exp(drop t)) (r * exp(--(drop t))) +
        --Cx(&1) pow j *
        split_transform f (--(r * exp(drop t))) (--(r * exp(--(drop t)))) =
        Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `drop t`;
                    `j:num`] PAIR_SPLIT_PARITY_SUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE; REAL_ADD_RINV;
                      COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `integral (:real^1) (\t:real^1. Cx(&0)) = Cx(&0)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
    MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
      PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V0:real`) THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `j:num`;
                  `max (V0:real) (&1)`] PAIR_ELLIPTIC_SWAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `integral (interval[lift(&0),lift(max V0 (&1))]) (\v:real^1. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{lift(&0)}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_INTERVAL_1; IN_SING;
                  LIFT_DROP] THEN
      X_GEN_TAC `v:real^1` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC PAIR_ELLIPTIC_SLICE_ODD_ZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(v = lift(&0))` THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP]
          THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]]) in
  prove
   (`!(m:num) (f:real^2^2->complex).
       smooth_compact_gl2r f /\ so2_bi_weight m f
       ==> (!(j:num) (r:real). m + 2 <= j /\ &0 < r
              ==> discrete_series_pairing j (split_transform f)
                    (elliptic_transform f) r = Cx(&0)) /\
           (!(j:num) (r:real). 2 <= j /\ ~EVEN(j + m) /\ &0 < r
              ==> discrete_series_pairing j (split_transform f)
                    (elliptic_transform f) r = Cx(&0))`,
    REPEAT STRIP_TAC THENL
     [ASM_CASES_TAC `EVEN((j:num) + m)` THENL
       [MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `j:num`; `r:real`]
          PAIR_PAIRING_EVEN_ZERO) THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `j:num`; `r:real`]
          PAIR_PAIRING_ODD_ZERO) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
      MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `j:num`; `r:real`]
        PAIR_PAIRING_ODD_ZERO) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let PAIR_SPLIT_SIDE_INTEGRABLE = prove
 (`!(m:num) (f:real^2^2->complex) (j:num) (r:real) (K:real->real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\
     (!x. K real_continuous (atreal x))
     ==> (\t:real^1. Cx(K(abs(drop t))) *
            (split_transform f (r * exp(drop t)) (r * exp(--(drop t))) +
             --Cx(&1) pow j *
             split_transform f (--(r * exp(drop t))) (--(r * exp(--(drop
                 t))))))
         integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `K:real->real`]
    PAIR_SPLIT_OUTER_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1 + --(&1) pow (j + m))` o
    MATCH_MP INTEGRABLE_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `drop t`;
                `j:num`] PAIR_SPLIT_PARITY_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;
