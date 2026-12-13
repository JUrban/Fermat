(* ========================================================================= *)
(* Lebesgue L2 spaces of an abstract measure space as Hilbert spaces:        *)
(* completeness (Riesz-Fischer, with an a.e. convergent subsequence),        *)
(* completeness of closed subspaces, orthogonal projection onto a closed     *)
(* subspace (nearest point and the pairing characterisation) and bounded     *)
(* extension of a Lipschitz map from a dense subset.                         *)
(* All lemmas are general top-level theorems.                                *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 37 theorems of this file are kept.  *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureconv.ml";;

let measurel2hilbert_saved_interface = !the_interface;;
prioritize_real();;

let MEASURE_LP_2_POW = prove
 (`!(m:A measure_space) (f:A->real^N).
     f IN measure_lp m (&2) <=>
     measure_measurable m f /\
     measure_real_integrable m (\x. norm(f x) pow 2)`,
  REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW]);;

let MEASURE_MEASURABLE_NORM_POW_2 = prove
 (`!(m:A measure_space) (f:A->real^N).
     measure_measurable m f
     ==> measure_measurable m (lift o (\x. norm(f x) pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`;
                 `\v:real^N. lift(v dot v)`]
         MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[o_DEF; NORM_POW_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_DOT2 THEN
  REWRITE_TAC[CONTINUOUS_AT_ID]);;

let MEASURE_MEASURABLE_POINTWISE_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N) (g:A->real^N).
     (!n. measure_measurable m (f n)) /\
     (!x. x IN measure_carrier m ==> ((\n. f n x) --> g x) sequentially)
     ==> measure_measurable m g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ t < (g x:real^N)$i} =
    UNIONS {UNIONS {INTERS {{x | x IN measure_carrier m /\
                  t + inv(&(SUC k)) < (f:num->A->real^N) (N + n) x$i}
                  | n IN (:num)} | N IN (:num)} | k IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; INTERS_GSPEC; IN_UNIV;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `&0 < ((g:A->real^N) x$i - t) / &2` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ONCE_REWRITE_TAC[REAL_ARCH_INV]] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k - 1` THEN
      SUBGOAL_THEN `SUC(k - 1) = k` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `((g:A->real^N) x$i - t) / &2`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
      X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `N + n:num`) THEN
      REWRITE_TAC[LE_ADD; dist] THEN
      MP_TAC(ISPECL [`(f:num->A->real^N) (N + n) x - g x`; `i:num`]
        COMPONENT_LE_NORM) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(&(SUC k))`) THEN
      REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:num` (MP_TAC o SPEC `N + M:num`)) THEN
      REWRITE_TAC[LE_ADD; LE_ADDR; dist] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
      MP_TAC(ISPECL [`(f:num->A->real^N) (N + M) x - g x`; `i:num`]
        COMPONENT_LE_NORM) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_SETS_INTERS_SEQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N + n:num`) THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN ASM_SIMP_TAC[]]);;

let MEASURE_LP_2_ADD = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> (\x. f x + g x) IN measure_lp m (&2)`,
  REWRITE_TAC[MEASURE_LP_2_POW] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_ADD] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. norm((f:A->real^N) x + g x) pow 2`;
                 `\x:A. &2 * norm((f:A->real^N) x) pow 2 +
                        &2 * norm((g:A->real^N) x) pow 2`]
         MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_NORM_POW_2 THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_ADD];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_REAL_INTEGRAL_LMUL];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `norm((f:A->real^N) x) - norm((g:A->real^N) x)`
      REAL_LE_POW_2) THEN
    MP_TAC(ISPECL [`2`; `norm((f:A->real^N) x + g x)`;
      `norm((f:A->real^N) x) + norm((g:A->real^N) x)`] REAL_POW_LE2) THEN
    REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE] THEN REAL_ARITH_TAC]);;

let MEASURE_LP_2_CMUL = prove
 (`!(m:A measure_space) (f:A->real^N) (c:real).
     f IN measure_lp m (&2) ==> (\x. c % f x) IN measure_lp m (&2)`,
  REWRITE_TAC[MEASURE_LP_2_POW; NORM_MUL; REAL_POW_MUL] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_CMUL; MEASURE_REAL_INTEGRAL_LMUL]);;

let MEASURE_LP_2_SUB = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> (\x. f x - g x) IN measure_lp m (&2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. (f:A->real^N) x - g x) = (\x. f x + (-- &1) % g x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC;
    MATCH_MP_TAC MEASURE_LP_2_ADD THEN ASM_SIMP_TAC[MEASURE_LP_2_CMUL]]);;

let MEASURE_LP_2_NORM_MUL_CAUCHY_SCHWARZ = prove
 (`!(m:A measure_space) (f:A->real^N) (g:A->real^M).
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> measure_real_integrable m (\x. norm(f x) * norm(g x)) /\
         measure_real_integral m (\x. norm(f x) * norm(g x)) pow 2 <=
         measure_real_integral m (\x. norm(f x) pow 2) *
         measure_real_integral m (\x. norm(g x) pow 2)`,
  REWRITE_TAC[MEASURE_LP_2_POW] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable m
      (lift o (\x:A. norm((f:A->real^N) x) * norm((g:A->real^M) x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^M`]
      MEASURE_MEASURABLE_PASTECART) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. pastecart ((f:A->real^N) x) ((g:A->real^M) x)`;
      `\v:real^(N,M)finite_sum. lift(norm(fstcart v) * norm(sndcart v))`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN REWRITE_TAC[o_DEF] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m
      (\x:A. norm((f:A->real^N) x) * norm((g:A->real^M) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. norm((f:A->real^N) x) * norm((g:A->real^M) x)`;
      `\x:A. norm((f:A->real^N) x) pow 2 + norm((g:A->real^M) x) pow 2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(SPEC `norm((f:A->real^N) x) - norm((g:A->real^M) x)`
        REAL_LE_POW_2) THEN
      MP_TAC(ISPECL [`norm((f:A->real^N) x)`; `norm((g:A->real^M) x)`]
        REAL_LE_MUL) THEN
      REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `aa = measure_real_integral m (\x:A. norm((f:A->real^N) x) pow
    2)` THEN
  ABBREV_TAC `bb = measure_real_integral m (\x:A. norm((g:A->real^M) x) pow
    2)` THEN
  ABBREV_TAC `cc = measure_real_integral m
                     (\x:A. norm((f:A->real^N) x) * norm((g:A->real^M) x))` THEN
  SUBGOAL_THEN `&0 <= (bb:real)` ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= (aa:real) + (-- &2 * t) * cc + t pow 2 * bb`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN
    MAP_EVERY EXPAND_TAC ["aa"; "bb"; "cc"] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. norm((f:A->real^N) x) pow 2 +
             (-- &2 * t) * (norm(f x) * norm((g:A->real^M) x)) +
             t pow 2 * norm(g x) pow 2`] MEASURE_REAL_INTEGRAL_POS_LE) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_REAL_INTEGRAL_LMUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(SPEC `norm((f:A->real^N) x) - t * norm((g:A->real^M) x)`
      REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(bb:real) = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_CASES_TAC `(cc:real) = &0` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(aa + &1) / (&2 * cc)`) THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(c = &0) ==> a + (-- &2 * ((a + &1) / (&2 * c))) * c = -- &1`] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `(cc:real) / bb`) THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(b = &0) ==> a + (-- &2 * (c / b)) * c + (c / b) pow 2 * b =
                    (a * b - c pow 2) / b`] THEN
    SUBGOAL_THEN `&0 < (bb:real)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_RDIV_EQ]] THEN
    REAL_ARITH_TAC]);;

let MEASURE_LNORM_2_SQRT = prove
 (`!(m:A measure_space) (f:A->real^N).
     f IN measure_lp m (&2)
     ==> &0 <= measure_real_integral m (\x. norm(f x) pow 2) /\
         measure_lnorm m (&2) f =
         sqrt(measure_real_integral m (\x. norm(f x) pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEASURE_LP_2_POW] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= measure_real_integral m (\x:A. norm((f:A->real^N) x)
    pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[measure_lnorm; RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_SQRT] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID]);;

let MEASURE_LNORM_2_TRIANGLE = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> measure_lnorm m (&2) (\x. f x + g x) <=
         measure_lnorm m (&2) f + measure_lnorm m (&2) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. (f:A->real^N) x + g x) IN measure_lp m (&2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_LP_2_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^N`]
    MEASURE_LP_2_NORM_MUL_CAUCHY_SCHWARZ) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (f:A->real^N) x + g x`]
    MEASURE_LNORM_2_SQRT) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real^N`] MEASURE_LNORM_2_SQRT) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`] MEASURE_LNORM_2_SQRT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integral m (\x:A. norm((f:A->real^N) x + g x) pow 2) <=
    measure_real_integral m (\x. norm(f x) pow 2) +
    &2 * measure_real_integral m (\x. norm(f x) * norm((g:A->real^N) x)) +
    measure_real_integral m (\x. norm(g x) pow 2)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_LP_2_POW]) THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. norm((f:A->real^N) x + g x) pow 2`;
      `\x:A. norm((f:A->real^N) x) pow 2 +
             &2 * (norm(f x) * norm((g:A->real^N) x)) + norm(g x) pow 2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_REAL_INTEGRAL_LMUL;
                 MEASURE_MEASURABLE_NORM_POW_2] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(ISPECL [`2`; `norm((f:A->real^N) x + g x)`;
      `norm((f:A->real^N) x) + norm((g:A->real^N) x)`] REAL_POW_LE2) THEN
    REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `aa = measure_real_integral m (\x:A. norm((f:A->real^N) x) pow
    2)` THEN
  ABBREV_TAC `bb = measure_real_integral m (\x:A. norm((g:A->real^N) x) pow
    2)` THEN
  ABBREV_TAC `cc = measure_real_integral m
                     (\x:A. norm((f:A->real^N) x) * norm((g:A->real^N) x))` THEN
  ABBREV_TAC `dd = measure_real_integral m
                     (\x:A. norm((f:A->real^N) x + g x) pow 2)` THEN
  SUBGOAL_THEN `cc <= sqrt aa * sqrt bb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_SIMP_TAC[REAL_LE_ADD; SQRT_POS_LE] THEN
  MP_TAC(SPEC `aa:real` SQRT_POW_2) THEN MP_TAC(SPEC `bb:real` SQRT_POW_2) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let MEASURE_LP_2_LIFT_NORM = prove
 (`!(m:A measure_space) (h:A->real^N).
     h IN measure_lp m (&2)
     ==> (lift o (\x. norm(h x))) IN measure_lp m (&2) /\
         measure_lnorm m (&2) (lift o (\x. norm(h x))) =
         measure_lnorm m (&2) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_lnorm; o_DEF; NORM_LIFT; REAL_ABS_NORM] THEN
  REWRITE_TAC[MEASURE_LP_2_POW; NORM_LIFT; REAL_ABS_NORM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->real^N`;
                 `\v:real^N. lift(norm v)`]
         MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_AT_ID]);;

let MEASURE_LNORM_2_SUM_NORM_LE = prove
 (`!(m:A measure_space) (h:num->A->real^N) n.
     (!k. h k IN measure_lp m (&2))
     ==> (lift o (\x. sum (0..n) (\k. norm(h k x)))) IN measure_lp m (&2) /\
         measure_lnorm m (&2) (lift o (\x. sum (0..n) (\k. norm(h k x)))) <=
         sum (0..n) (\k. measure_lnorm m (&2) (h k))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUM_SING_NUMSEG] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(h:num->A->real^N) 0`]
      MEASURE_LP_2_LIFT_NORM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(h:num->A->real^N) (SUC n)`]
    MEASURE_LP_2_LIFT_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `lift o (\x:A. sum (0..SUC n) (\k. norm((h:num->A->real^N) k x))) =
    (\x. (lift o (\x. sum (0..n) (\k. norm(h k x)))) x +
         (lift o (\x. norm(h (SUC n) x))) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; SUM_CLAUSES_NUMSEG; LE_0; LIFT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_LP_2_ADD THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `measure_lnorm m (&2) (lift o (\x:A. sum (0..n)
       (\k. norm((h:num->A->real^N) k x)))) +
    measure_lnorm m (&2) (lift o (\x:A. norm((h:num->A->real^N) (SUC n) x)))`
      THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_LNORM_2_TRIANGLE THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let MEASURE_MEASURABLE_CASES_ZERO = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
     e IN measure_sets m /\ measure_measurable m f
     ==> measure_measurable m (\x. if x IN e then f x else vec 0)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[measure_measurable]) THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\
         (if x IN e then (f:A->real^N) x else vec 0) IN u} =
    (e INTER {x | x IN measure_carrier m /\ f x IN u}) UNION
    (if vec 0 IN u then measure_carrier m DIFF e else {})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_UNION] THEN
    X_GEN_TAC `x:A` THEN
    MAP_EVERY ASM_CASES_TAC [`(x:A) IN e`; `vec 0 IN (u:real^N->bool)`] THEN
    ASM_REWRITE_TAC[IN_DIFF; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[];
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER;
                 MEASURE_SETS_EMPTY]]);;

let REAL_CAUCHY_FAST_SUBSEQUENCE = prove
 (`!d:num->num->real.
     (!e. &0 < e ==> ?N. !p q. N <= p /\ N <= q ==> d p q < e)
     ==> ?r:num->num.
           (!i j. i < j ==> r i < r j) /\
           (!k p q. r k <= p /\ r k <= q ==> d p q < inv(&2 pow k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN `n:num` o SPEC `inv(&2 pow n)`) THEN
  SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_POW2; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num->num`) THEN
  SUBGOAL_THEN
   `?r:num->num. (!n. N n <= r n) /\ (!n. r(n) < r(SUC n))`
  MP_TAC THENL
   [MATCH_MP_TAC DEPENDENT_CHOICE THEN
    REWRITE_TAC[ARITH_RULE `a <= x /\ b < x <=> MAX a (SUC b) <= x`] THEN
    MESON_TAC[LE_REFL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num->num`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_REWRITE_TAC[LT_TRANS];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[LE_TRANS]]);;

let NORM_SUB_LE_SUM_NORM_DIFFS = prove
 (`!(a:num->real^N) k.
     norm(a (SUC k) - a 0) <= sum (0..k) (\j. norm(a (SUC j) - a j))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_REFL] THEN
  POP_ASSUM MP_TAC THEN NORM_ARITH_TAC);;

let SUM_NORM_DIFFS_CONVERGENT = prove
 (`!(a:num->real^N) l.
     ((\n. sum (0..n) (\j. norm(a (SUC j) - a j))) ---> l) sequentially
     ==> ?y. (a --> y) sequentially /\ norm(y - a 0) <= l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. sum (0..n) (\j. norm((a:num->real^N) (SUC j) - a j)) <= l`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND)
     THEN
    EXISTS_TAC `\n. sum (0..n) (\j. norm((a:num->real^N) (SUC j) - a j))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `n:num` THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET_NUMSEG; NORM_POS_LE; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `summable (from 0) (\j. (a:num->real^N) (SUC j) - a j)`
  MP_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\j. norm((a:num->real^N) (SUC j) - a j)` THEN CONJ_TAC THENL
     [REWRITE_TAC[summable; sums; FROM_INTER_NUMSEG; GSYM LIFT_SUM] THEN
      EXISTS_TAC `lift l` THEN
      UNDISCH_TAC `((\n. sum (0..n) (\j. norm((a:num->real^N) (SUC j) - a j)))
                    ---> l) sequentially` THEN
      REWRITE_TAC[TENDSTO_REAL; o_DEF];
      EXISTS_TAC `0` THEN REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[summable; sums; FROM_INTER_NUMSEG; ADD1; VSUM_DIFFS_ALT; LE_0]
    THEN
  DISCH_THEN(X_CHOOSE_TAC `z:real^N`) THEN
  EXISTS_TAC `z + (a:num->real^N) 0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `1` THEN
    MP_TAC(ISPECL [`sequentially`; `(a:num->real^N) 0`] LIM_CONST) THEN
    UNDISCH_TAC `((\n. (a:num->real^N) (n + 1) - a 0) --> z) sequentially` THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP LIM_ADD) THEN
    REWRITE_TAC[VECTOR_ARITH `(x - y) + y:real^N = x`];
    REWRITE_TAC[VECTOR_ARITH `(z + y) - y:real^N = z`] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. (a:num->real^N) (n + 1) - a 0` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[GSYM ADD1] THEN
    ASM_MESON_TAC[NORM_SUB_LE_SUM_NORM_DIFFS; REAL_LE_TRANS]]);;

let MEASURE_LP_2_SUM_NORM_SQUARE_LIMIT = prove
 (`!(m:A measure_space) (h:num->A->real^N) b.
     (!k. h k IN measure_lp m (&2)) /\
     (!n. sum (0..n) (\k. measure_lnorm m (&2) (h k)) <= b)
     ==> ?G. measure_real_integrable m G /\
             measure_ae m
              (\x. ?l. ((\n. sum (0..n) (\k. norm(h k x))) ---> l)
                sequentially /\
                       l pow 2 = G x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (b:real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `(h:num->A->real^N) 0`]
      MEASURE_LNORM_2_SQRT) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[SUM_SING_NUMSEG] THEN
    MESON_TAC[SQRT_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m
          (\x:A. sum (0..n) (\k. norm((h:num->A->real^N) k x)) pow 2) /\
        measure_real_integral m
          (\x:A. sum (0..n) (\k. norm((h:num->A->real^N) k x)) pow 2)
        <= b pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:num->A->real^N`; `n:num`]
      MEASURE_LNORM_2_SUM_NORM_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `lift o (\x:A. sum (0..n) (\k. norm((h:num->A->real^N) k x)))`]
      MEASURE_LNORM_2_SQRT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_LP_2_POW; o_DEF; NORM_LIFT;
                                REAL_POW2_ABS]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(measure_real_integral m
        (\x:A. sum (0..n) (\k. norm((h:num->A->real^N) k x)) pow 2)) pow 2` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_REFL];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
      ASM_SMT_TAC[REAL_LE_TRANS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\n x:A. sum (0..n) (\k. norm((h:num->A->real^N) k x)) pow 2`;
    `(b:real) pow 2`] MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    SIMP_TAC[SUM_POS_LE_NUMSEG; NORM_POS_LE; SUM_CLAUSES_NUMSEG; LE_0;
             REAL_LE_ADDR];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:A->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `G:A->real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    MEASURE_AE_MONO)) THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?l. ((\n. sum (0..n) (\k. norm((h:num->A->real^N) k x))) ---> l)
        sequentially`
  MP_TAC THENL
   [REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  MATCH_MP_TAC CONVERGENT_BOUNDED_INCREASING THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
  REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `&1 + (c:real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_REFL]; MESON_TAC[REAL_LE_TRANS];
      SIMP_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR; NORM_POS_LE]];
    X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    MP_TAC(SPEC `sum (0..n) (\k. norm((h:num->A->real^N) k x)) - &1`
      REAL_LE_POW_2) THEN
    MP_TAC(ISPECL [`0`; `n:num`; `\k. norm((h:num->A->real^N) k x)`]
      SUM_POS_LE_NUMSEG) THEN
    REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. sum (0..n) (\k. norm((h:num->A->real^N) k x)) pow 2` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MP_TAC(ISPECL [`sequentially`;
    `\n. sum (0..n) (\k. norm((h:num->A->real^N) k x))`; `l:real`; `2`]
    REALLIM_POW) THEN
  ASM_REWRITE_TAC[]);;


let MEASURE_LP_2_FAST_CAUCHY_AE_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N).
     (!n. f n IN measure_lp m (&2)) /\
     (!k. measure_lnorm m (&2) (\x. f (SUC k) x - f k x) <= inv(&2 pow k))
     ==> ?g. g IN measure_lp m (&2) /\
             measure_ae m (\x. ((\k. f k x) --> g x) sequentially)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\k x. (f:num->A->real^N) (SUC k) x - f k x`; `&2:real`]
    MEASURE_LP_2_SUM_NORM_SQUARE_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (0..n) (\k. inv(&2) pow k)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_REWRITE_TAC[REAL_POW_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. sum (0..n) (\k. inv(&2) pow k) = &2 - &2 * inv(&2) pow (SUC n)`
    (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; real_pow] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`inv(&2)`; `SUC n`] REAL_POW_LE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:A->real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. ?y. x IN measure_carrier m /\ ~(x IN n0)
            ==> ((\k. (f:num->A->real^N) k x) --> y) sequentially /\
                norm(y - f 0 x) pow 2 <= (G:A->real) x`
  MP_TAC THENL
   [X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN measure_carrier m /\ ~(x IN n0)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\k. (f:num->A->real^N) k x`; `l:real`]
      SUM_NORM_DIFFS_CONVERGENT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:real^N` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `l pow 2 = (G:A->real) x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:A->real^N`)] THEN
  EXISTS_TAC
   `\x. if x IN measure_carrier m DIFF n0 then (y:A->real^N) x else vec 0` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[measure_ae] THEN EXISTS_TAC `n0:A->bool` THEN
    ASM_SIMP_TAC[IN_DIFF]] THEN
  REWRITE_TAC[MEASURE_LP_2_POW] THEN
  SUBGOAL_THEN
   `measure_measurable m
     (\x. if x IN measure_carrier m DIFF n0 then (y:A->real^N) x else vec 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_POINTWISE_LIMIT THEN
    EXISTS_TAC `\k x. if x IN measure_carrier m DIFF n0
                      then (f:num->A->real^N) k x else vec 0` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN MATCH_MP_TAC MEASURE_MEASURABLE_CASES_ZERO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER;
                   MEASURE_NULL_IMP_SETS] THEN
      MP_TAC(ISPEC `k:num` (ASSUME
        `!n. (f:num->A->real^N) n IN measure_lp m (&2)`)) THEN
      SIMP_TAC[MEASURE_LP_2_POW; ETA_AX];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[LIM_CONST] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `measure_real_integrable m (\x. abs((G:A->real) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `G:A->real`]
      MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. norm((f:num->A->real^N) 0 x) pow 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `0` (ASSUME
      `!n. (f:num->A->real^N) n IN measure_lp m (&2)`)) THEN
    SIMP_TAC[MEASURE_LP_2_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
     `\x. norm(if x IN measure_carrier m DIFF n0 then (y:A->real^N) x
               else vec 0) pow 2`;
     `\x. &2 * norm((f:num->A->real^N) 0 x) pow 2 + &2 * abs((G:A->real) x)`]
     MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_NORM_POW_2 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2; IN_DIFF] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `norm((y:A->real^N) x) <= norm((f:num->A->real^N) 0 x) + norm(y x - f 0 x)`
    ASSUME_TAC THENL [NORM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(norm((f:num->A->real^N) 0 x) + norm((y:A->real^N) x - f 0 x)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    MP_TAC(SPEC `norm((f:num->A->real^N) 0 x) - norm((y:A->real^N) x - f 0 x)`
      REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(G:A->real) x` REAL_ABS_LE) THEN
    UNDISCH_TAC `norm((y:A->real^N) x - f 0 x) pow 2 <= (G:A->real) x` THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[NORM_0] THEN
    MP_TAC(SPEC `norm((f:num->A->real^N) 0 x)` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(G:A->real) x` REAL_ABS_POS) THEN REAL_ARITH_TAC]);;

let MEASURE_LP_2_CAUCHY_AE_SUBSEQUENCE_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N) g (r:num->num).
     (!n. f n IN measure_lp m (&2)) /\ g IN measure_lp m (&2) /\
     (!e. &0 < e
          ==> ?N. !p q. N <= p /\ N <= q
                        ==> measure_lnorm m (&2) (\x. f p x - f q x) < e) /\
     (!i j. i < j ==> r i < r j) /\
     measure_ae m (\x. ((\k. f (r k) x) --> g x) sequentially)
     ==> ((\n. measure_lnorm m (&2) (\x. f n x - g x)) ---> &0)
         sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!e. &0 < e
        ==> ?N. !p q. N <= p /\ N <= q
                      ==> measure_lnorm m (&2)
                            (\x. (f:num->A->real^N) p x - f q x) < e` THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
     `\k x. norm((f:num->A->real^N) n x - f ((r:num->num) k) x) pow 2`;
     `\x. norm((f:num->A->real^N) n x - (g:A->real^N) x) pow 2`]
     MEASURE_FATOU) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real^N) n`;
                     `(f:num->A->real^N) ((r:num->num) k)`]
        MEASURE_LP_2_SUB) THEN
      ASM_SIMP_TAC[MEASURE_LP_2_POW];
      GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REWRITE_TAC[REAL_LE_POW_2];
      MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real^N) n`;
                     `g:A->real^N`] MEASURE_LP_2_SUB) THEN
      ASM_SIMP_TAC[MEASURE_LP_2_POW];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        MEASURE_AE_MONO)) THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`sequentially`;
        `\k. norm((f:num->A->real^N) n x - f ((r:num->num) k) x)`;
        `norm((f:num->A->real^N) n x - (g:A->real^N) x)`; `2`]
        REALLIM_POW) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN
      MATCH_MP_TAC LIM_NORM THEN MATCH_MP_TAC LIM_SUB THEN
      ASM_REWRITE_TAC[LIM_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(e / &2) pow 2`) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_HALF] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MONOTONE_BIGGER) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVENTUALLY_SEQUENTIALLY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M + N:num`) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `(r:num->num) (M + N)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LE_TRANS; ARITH_RULE `N <= M + N:num`]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\x. (f:num->A->real^N) n x - f ((r:num->num) (M + N)) x`]
    MEASURE_LNORM_2_SQRT) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\x. (f:num->A->real^N) n x - (g:A->real^N) x`]
    MEASURE_LNORM_2_SQRT) THEN
  SUBGOAL_THEN
   `(\x. (f:num->A->real^N) n x - (g:A->real^N) x) IN measure_lp m (&2) /\
    (\x. f n x - f ((r:num->num) (M + N)) x) IN measure_lp m (&2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LT_LSQRT THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(measure_real_integral m
      (\x. norm((f:num->A->real^N) n x - f ((r:num->num) (M + N)) x) pow 2))
    pow 2 < (e / &2) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[SQRT_POS_LE] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[SQRT_POW_2]] THEN
  MP_TAC(SPECL [`e:real`; `2`] REAL_POW_LT) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let MEASURE_LP_2_COMPLETE = prove
 (`!(m:A measure_space) (f:num->A->real^N).
     (!n. f n IN measure_lp m (&2)) /\
     (!e. &0 < e
          ==> ?N. !p q. N <= p /\ N <= q
                        ==> measure_lnorm m (&2) (\x. f p x - f q x) < e)
     ==> ?g (r:num->num).
           g IN measure_lp m (&2) /\
           ((\n. measure_lnorm m (&2) (\x. f n x - g x)) ---> &0)
           sequentially /\
           (!i j. i < j ==> r i < r j) /\
           measure_ae m (\x. ((\k. f (r k) x) --> g x) sequentially)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
    `\p q. measure_lnorm m (&2) (\x. (f:num->A->real^N) p x - f q x)`
    REAL_CAUCHY_FAST_SUBSEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\k. (f:num->A->real^N) ((r:num->num) k)`]
    MEASURE_LP_2_FAST_CAUCHY_AE_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      REWRITE_TAC[LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real^N` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:A->real^N`; `r:num->num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_LP_2_CAUCHY_AE_SUBSEQUENCE_LIMIT THEN
  EXISTS_TAC `r:num->num` THEN ASM_REWRITE_TAC[]);;

let MEASURE_LP_2_DOT_INTEGRABLE = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> measure_real_integrable m (\x. f x dot g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. norm((f:A->real^N) x + g x) pow 2) /\
    measure_real_integrable m (\x. norm(f x - g x) pow 2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^N`]
      MEASURE_LP_2_ADD) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^N`]
      MEASURE_LP_2_SUB) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[MEASURE_LP_2_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f:A->real^N) x dot g x) =
    (\x. inv(&4) * (norm(f x + g x) pow 2 - norm(f x - g x) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NORM_POW_2; DOT_LADD; DOT_RADD; DOT_LSUB;
                DOT_RSUB; DOT_SYM] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_REAL_INTEGRAL_SUB]]);;

let MEASURE_LNORM_2_EQ_0_AE = prove
 (`!(m:A measure_space) (h:A->real^N).
     h IN measure_lp m (&2) /\ measure_lnorm m (&2) h = &0
     ==> measure_ae m (\x. h x = vec 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->real^N`] MEASURE_LNORM_2_SQRT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((h:A->real^N) x) pow 2`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(h:A->real^N) IN measure_lp m (&2)` THEN
      SIMP_TAC[MEASURE_LP_2_POW];
      ASM_MESON_TAC[SQRT_EQ_0]];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_AE_MONO)) THEN
    REWRITE_TAC[REAL_POW_EQ_0; NORM_EQ_0; ARITH_EQ] THEN SIMP_TAC[]]);;

let MEASURE_LNORM_2_SUB_TRIANGLE = prove
 (`!(m:A measure_space) (f:A->real^N) g h.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2) /\
     h IN measure_lp m (&2)
     ==> measure_lnorm m (&2) (\x. f x - h x) <=
         measure_lnorm m (&2) (\x. f x - g x) +
         measure_lnorm m (&2) (\x. g x - h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->real^N) x - g x`;
    `\x. (g:A->real^N) x - h x`] MEASURE_LNORM_2_TRIANGLE) THEN
  REWRITE_TAC[VECTOR_ARITH `(f - g) + (g - h):real^N = f - h`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC MEASURE_LP_2_SUB THEN ASM_REWRITE_TAC[]);;

let MEASURE_LP_2_ZERO = prove
 (`!m:A measure_space.
     (\x. vec 0:real^N) IN measure_lp m (&2) /\
     measure_lnorm m (&2) (\x. vec 0:real^N) = &0`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\x. vec 0:real^N) IN measure_lp (m:A measure_space) (&2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_LP_2_POW; NORM_0; MEASURE_MEASURABLE_CONST] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. vec 0:real^N`]
      MEASURE_LNORM_2_SQRT) THEN
    ASM_REWRITE_TAC[NORM_0] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SIMP_TAC[MEASURE_REAL_INTEGRAL_ZERO; SQRT_0]]);;

the_interface := measurel2hilbert_saved_interface;;
