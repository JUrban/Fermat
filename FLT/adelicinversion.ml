(* ========================================================================= *)
(* Lemmas for adelic Fourier inversion, first step (adelic Fourier           *)
(* analysis).                                                                *)
(* ADELIC_FOURIER_PURE_TENSOR: for Haar measures m, mi, nu on the adeles,    *)
(* the infinite adeles and the finite adeles of a number field there is c >  *)
(* 0 such that the adelic Fourier transform of a pure tensor g(FST x) *      *)
(* h(SND x) is Cx c times the product of the transforms of g and h (g        *)
(* continuous and integrable on the infinite adeles, h Schwartz-Bruhat on    *)
(* the finite adeles). The helpers are local afp_* lets.                     *)
(* MIXED_SPACE_FOURIER_SCHWARTZ: the Fourier transform (trace pairing        *)
(* written out) of a Schwartz function on the mixed space of a number field  *)
(* is again Schwartz; its helpers are local lets.                            *)
(* ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD: the shape of a nontrivial    *)
(* additive character on the infinite adeles; its helpers are local lets.    *)
(* MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE: for a number field k, a Haar   *)
(* measure mu on the mixed space, a Schwartz function g on it, a fractional  *)
(* ideal J and an injective enumeration E of the trace dual of J, the norms  *)
(* of the Fourier transform of g at the points E n times a character are     *)
(* summable (a common denominator d of the trace dual reduces the sum to one *)
(* over the integers of k, which MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE   *)
(* bounds); its helpers are local lets.                                      *)
(* mixed_pair_schwartz, MIXED_SPACE_PAIR_FOURIER_SCHWARTZ and                *)
(* MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE: the same on the pair      *)
(* space of a number field (two copies of the mixed space, index sets X      *)
(* CROSS (:bool)): Schwartz functions on it, their Fourier transforms are    *)
(* again Schwartz, and for an injective enumeration E of the product of two  *)
(* copies of the trace dual of a fractional ideal J the norms of the Fourier *)
(* transform of such a g times a character at the points E n are summable;   *)
(* the helpers are local lets.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "FLT/adelicpoisson.ml";;
needs "FLT/measureconv.ml";;
needs "Multivariate/realanalysis_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a pure tensor.                                   *)
(* ------------------------------------------------------------------------- *)

let ADELIC_FOURIER_PURE_TENSOR =
  let afp_haar = prove
   (`!(k:A ring) m mi nu.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu
       ==> ?a. &0 < a /\
               measure_carrier m = measure_carrier (prod_measure mi nu) /\
               !s. s IN measure_sets (prod_measure mi nu) /\ s IN measure_sets m
                   ==> (s IN measure_finite m <=>
                        s IN measure_finite (prod_measure mi nu)) /\
                       measure_value m s =
                       a * measure_value (prod_measure mi nu) s`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
      HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group(adele_ring(k:A ring))`;
                          `adele_topology(k:A ring)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
    REWRITE_TAC[adele_ring; adele_topology; RING_ADDITIVE_GROUP_PROD_RING] THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]) in

  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let afp_pscale = prove
   (`!(m:B measure_space) m' a (g:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
       (!x. x IN measure_carrier m ==> &0 <= g x)
       ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
           measure_real_integral m' g = a * measure_real_integral m g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
           measure_finite m' <=>
           {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
          measure_value m' {x | x IN measure_carrier m /\ t < g x} =
          a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                             `measure_measurable m (lift o (g:B->real))`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afp_ric];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in

  let afp_rscale = prove
   (`!(m:B measure_space) m' a (f:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
       ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
           measure_real_integral m' f = a * measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:B->real.
        measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
            measure_real_integral m' g = a * measure_real_integral m g`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_pscale THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]) in

  let afp_vscale = prove
   (`!(m:B measure_space) m' a (f:B->real^N).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m f /\ measure_measurable m' f
       ==> (measure_integrable m' f <=> measure_integrable m f) /\
           measure_integral m' f = a % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
              measure_measurable m' (lift o (\x. f x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                             `measure_measurable m (f:B->real^N)`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
               measure_real_integrable m (\x. f x$i)) /\
              measure_real_integral m' (\x. f x$i) =
              a * measure_real_integral m (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_rscale THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in

  let afp_nrm = prove
   (`!m (f:A->real^N).
       measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (f:A->real^N)` ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[measure_integrable])
        THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. n <= dimindex(:N)
          ==> measure_real_integrable m
               (\x. sum(1..n) (\i. abs((f:A->real^N) x$i)))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; MEASURE_REAL_INTEGRAL_ZERO];
        DISCH_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC
          n`] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
                       `\x:A. sum(1..n) (\i. abs((f:A->real^N) x$i))`;
                       `\x:A. abs((f:A->real^N) x$(SUC n))`]
                      MEASURE_REAL_INTEGRAL_ADD) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `SUC n` o REWRITE_RULE[measure_integrable])
          THEN
        ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o
                   ONCE_REWRITE_RULE[MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->real^N) x)`;
                   `\x:A. sum(1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
                  MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[LE_REFL; NORM_POS_LE; NORM_LE_L1]) in

  let afp_tensor = prove
   (`!(m1:A measure_space) (m2:B measure_space) (G:A->complex) (H:B->complex).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_integrable m1 G /\ measure_integrable m2 H /\
       measure_measurable (prod_measure m1 m2) (\z. G(FST z) * H(SND z))
       ==> measure_integrable (prod_measure m1 m2) (\z. G(FST z) * H(SND z)) /\
           measure_integral (prod_measure m1 m2) (\z. G(FST z) * H(SND z)) =
           measure_integral m1 G * measure_integral m2 H`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
       measure_space))
        (\z. norm((G:A->complex)(FST z)) * norm((H:B->complex)(SND z)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[FST; SND] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\z. norm((G:A->complex)(FST z)) * norm((H:B->complex)(SND
           z))) =
          (lift o norm) o (\z. G(FST z) * H(SND z))`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_NORM_MUL]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
        REWRITE_TAC[o_DEF; CONTINUOUS_AT_LIFT_NORM];
        SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; afp_nrm];
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; afp_nrm] THEN
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; afp_nrm]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (prod_measure (m1:A measure_space) (m2:B
       measure_space))
        (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      UNDISCH_TAC
       `measure_measurable (prod_measure (m1:A measure_space) (m2:B
         measure_space))
          (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))` THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; MEASURE_MEASURABLE_REAL;
                  o_THM] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FST; SND; MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]) in

  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in

  let afp_pmeas = prove
   (`!(top1:A topology) (top2:B topology) m1 m2 (q:A#B->real^N).
       second_countable top1 /\ second_countable top2 /\
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_carrier m1 = topspace top1 /\
       measure_carrier m2 = topspace top2 /\
       (!u. open_in top1 u ==> u IN measure_sets m1) /\
       (!v. open_in top2 v ==> v IN measure_sets m2) /\
       continuous_map (prod_topology top1 top2,euclidean) q
       ==> measure_measurable (prod_measure m1 m2) q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top1:A topology`; `top2:B topology`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    REWRITE_TAC[GSYM TOPSPACE_PROD_TOPOLOGY] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in

  let afp_bdd = prove
   (`!m (q:A->real^N) k B.
       measure_measurable m q /\ k IN measure_finite m /\
       (!x. x IN measure_carrier m ==> norm(q x) <= B) /\
       (!x. x IN measure_carrier m /\ ~(x IN k) ==> q x = vec 0)
       ==> measure_integrable m q`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. (q:A->real^N) x$i))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_MEASURABLE_COMPONENTWISE]) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `k:A->bool`;
                   `abs(B:real) + &1`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((q:A->real^N) x$i)`;
                   `\x:A. &0 + (if x IN k then abs(B:real) + &1 else &0)`]
                  MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`(q:A->real^N) x`; `i:num`] COMPONENT_LE_NORM) THEN
      SUBGOAL_THEN `norm((q:A->real^N) x) <= B` MP_TAC THENL
       [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
      ASM_SIMP_TAC[VEC_COMPONENT; REAL_ABS_0; REAL_LE_REFL; REAL_ADD_LID]]) in

  let afp_sbint = prove
   (`!(top:A topology) m (q:A->complex) h.
       radon_measure top m /\ schwartz_bruhat top h /\
       measure_measurable m q /\
       (!x. x IN topspace top ==> norm(q x) <= norm(h x))
       ==> measure_integrable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
    SUBGOAL_THEN `continuous_map (top,euclidean) (h:A->complex)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN; SUBSET_UNIV];
       ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN topspace top /\
          ~(x IN top closure_of
                 {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))})
          ==> h x = Cx(&0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[TAUT `p /\ ~q ==> r <=> p /\ ~r ==> q`] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MESON[CLOSURE_OF_SUBSET; SUBSET]
       `!top s x:A. s SUBSET topspace top /\ x IN s ==> x IN top closure_of
         s`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?B. &0 < B /\ !x. x IN topspace top ==> norm((h:A->complex) x) <= B`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `bounded(IMAGE (h:A->complex)
          (top closure_of {x | x IN topspace top /\ ~(h x = Cx(&0))}))`
      MP_TAC THENL
       [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
        REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `x IN top closure_of
             {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC afp_bdd THEN
    MAP_EVERY EXISTS_TAC
     [`top closure_of {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`;
      `B:real`] THEN
    UNDISCH_TAC `radon_measure (top:A topology) m` THEN
    REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_TRANS];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_LE_0] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm((h:A->complex) x)` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL]]) in

  let afp_ccomp = prove
   (`!(top:A topology) (top':B topology) (f:A->B) (p:B->complex).
       continuous_map (top,top') f /\ continuous_map (top',euclidean) p
       ==> continuous_map (top,euclidean) (\x. p(f x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. (p:B->complex)((f:A->B) x)) = p o f` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ASM_MESON_TAC[CONTINUOUS_MAP_COMPOSE]]) in

  let afp_gcont = prove
   (`!(k:A ring) psi g w.
       number_field k /\ adelic_additive_character k psi /\
       continuous_map (infinite_adele_topology k,euclidean) g /\
       w IN ring_carrier(adele_ring k)
       ==> continuous_map (infinite_adele_topology k,euclidean)
            (\u. psi(ring_neg (infinite_adele_ring k)
                       (ring_mul (infinite_adele_ring k) u (FST w)),
                     ring_0 (finite_adele_ring(ring_of_integers k))) * g u)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `FST w IN ring_carrier(infinite_adele_ring(k:A ring)) /\
      SND w IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `w IN ring_carrier(adele_ring(k:A ring))` THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC afp_ccomp THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    MP_TAC(ISPEC `ring_of_integers(k:A ring)`
      TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN ASM_SMT_TAC[topological_ring];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_SMT_TAC[topological_ring; RING_0]]) in

  let afp_hcont = prove
   (`!(k:A ring) psi h w.
       number_field k /\ adelic_additive_character k psi /\
       schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h /\
       w IN ring_carrier(adele_ring k)
       ==> continuous_map (finite_adele_topology(ring_of_integers k),euclidean)
            (\v. psi(ring_0 (infinite_adele_ring k),
                     ring_neg (finite_adele_ring(ring_of_integers k))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          v (SND w))) * h v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `FST w IN ring_carrier(infinite_adele_ring(k:A ring)) /\
      SND w IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `w IN ring_carrier(adele_ring(k:A ring))` THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN CONJ_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `schwartz_bruhat (finite_adele_topology(ring_of_integers(k:A ring)))
          h` THEN
      REWRITE_TAC[schwartz_bruhat; CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN;
                  SUBSET_UNIV] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC afp_ccomp THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    MP_TAC(ISPEC `ring_of_integers(k:A ring)`
      TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_SMT_TAC[topological_ring; RING_0];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN ASM_SMT_TAC[topological_ring]]) in

  let afp_comb = prove
   (`!(m:(A#B) measure_space) (m1:A measure_space) (m2:B measure_space) a
      (f:A#B->complex) (G:A->complex) (H:B->complex) top1 top2.
       &0 < a /\
       measure_carrier m = measure_carrier (prod_measure m1 m2) /\
       (!s. s IN measure_sets (prod_measure m1 m2) /\ s IN measure_sets m
            ==> (s IN measure_finite m <=>
                 s IN measure_finite (prod_measure m1 m2)) /\
                measure_value m s = a * measure_value (prod_measure m1 m2) s) /\
       radon_measure (prod_topology top1 top2) m /\
       radon_measure top1 m1 /\ radon_measure top2 m2 /\
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       second_countable top1 /\ second_countable top2 /\
       continuous_map (top1,euclidean) G /\ continuous_map (top2,euclidean) H /\
       measure_integrable m1 G /\ measure_integrable m2 H /\
       (!x. x IN topspace(prod_topology top1 top2)
            ==> f x = G(FST x) * H(SND x))
       ==> measure_integral m f =
           Cx a * measure_integral m1 G * measure_integral m2 H`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology top1 top2,euclidean)
        (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN CONJ_TAC THEN
      MATCH_MP_TAC afp_ccomp THENL
       [EXISTS_TAC `top1:A topology`; EXISTS_TAC `top2:B topology`] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure (m1:A measure_space) (m2:B
       measure_space))
        (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC afp_pmeas THEN
      MAP_EVERY EXISTS_TAC [`top1:A topology`; `top2:B topology`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (m:(A#B) measure_space)
        (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC afp_cmeas THEN
      EXISTS_TAC `prod_topology (top1:A topology) (top2:B topology)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `G:A->complex`; `H:B->complex`] afp_tensor) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `m:(A#B) measure_space`; `a:real`;
                   `\z. (G:A->complex)(FST z) * (H:B->complex)(SND z)`]
                  afp_vscale) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:(A#B) measure_space`; `f:A#B->complex`;
                   `\z. (G:A->complex)(FST z) * (H:B->complex)(SND z)`]
                  MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[radon_measure];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_CMUL]) in

  let afp_dom = prove
   (`!(top:A topology) m (p:A->complex) g.
       radon_measure top m /\ continuous_map (top,euclidean) (\x. p x * g x) /\
       (measure_integrable m g \/ schwartz_bruhat top g) /\
       (!x. x IN topspace top ==> norm(p x) = &1)
       ==> measure_integrable m (\x. p x * g x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC afp_sbint THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `g:A->complex`] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID; REAL_LE_REFL] THEN
      MATCH_MP_TAC afp_cmeas THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `measure_measurable m (\x. (p:A->complex) x * g x)`
      MP_TAC THENL
     [MATCH_MP_TAC afp_cmeas THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN DISCH_TAC THEN
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL; o_THM] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((p:A->complex) x * g x)`;
                   `\x. norm((g:A->complex) x)`]
                     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    ASM_SIMP_TAC[afp_nrm]) in

  let afp_split = prove
   (`!(r1:A ring) (r2:B ring) (psi:A#B->complex) (g:A->complex) (h:B->complex)
      x1 x2 w1 w2.
       (!x y. x IN ring_carrier(prod_ring r1 r2) /\
              y IN ring_carrier(prod_ring r1 r2)
              ==> psi(ring_add (prod_ring r1 r2) x y) = psi x * psi y) /\
       x1 IN ring_carrier r1 /\ x2 IN ring_carrier r2 /\
       w1 IN ring_carrier r1 /\ w2 IN ring_carrier r2
       ==> psi(ring_neg (prod_ring r1 r2)
                 (ring_mul (prod_ring r1 r2) (x1,x2) (w1,w2))) * g x1 * h x2 =
           (psi(ring_neg r1 (ring_mul r1 x1 w1),ring_0 r2) * g x1) *
           (psi(ring_0 r1,ring_neg r2 (ring_mul r2 x2 w2)) * h x2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(ring_neg (r1:A ring) (ring_mul r1 x1 w1),ring_0 (r2:B ring))`;
      `(ring_0 (r1:A ring),ring_neg (r2:B ring) (ring_mul r2 x2 w2))`]) THEN
    ASM_SIMP_TAC[PROD_RING; IN_CROSS; RING_0; RING_NEG; RING_MUL;
                 RING_ADD_RZERO; RING_ADD_LZERO] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]) in

  let afp_split2 = prove
   (`!(r1:A ring) (r2:B ring) (psi:A#B->complex) (g:A->complex) (h:B->complex)
      x w.
       (!x y. x IN ring_carrier(prod_ring r1 r2) /\
              y IN ring_carrier(prod_ring r1 r2)
              ==> psi(ring_add (prod_ring r1 r2) x y) = psi x * psi y) /\
       x IN ring_carrier(prod_ring r1 r2) /\ w IN ring_carrier(prod_ring r1 r2)
       ==> psi(ring_neg (prod_ring r1 r2) (ring_mul (prod_ring r1 r2) x w)) *
           g(FST x) * h(SND x) =
           (psi(ring_neg r1 (ring_mul r1 (FST x) (FST w)),ring_0 r2) * g(FST
             x)) *
           (psi(ring_0 r1,ring_neg r2 (ring_mul r2 (SND x) (SND w))) * h(SND
             x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `psi:A#B->complex`; `g:A->complex`;
                   `h:B->complex`; `FST(x:A#B)`; `SND(x:A#B)`; `FST(w:A#B)`;
                   `SND(w:A#B)`] afp_split) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PROD_RING]) THEN ASM_SMT_TAC[IN_CROSS;
      PAIR]) in

  let isc s th = try fst(dest_const(fst(strip_comb(concl th)))) = s
                 with Failure _ -> false in
  prove
 (`!(k:A ring) m mi nu.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu
     ==> ?c. &0 < c /\
             !psi g h w.
               adelic_additive_character k psi /\
               continuous_map (infinite_adele_topology k,euclidean) g /\
               measure_integrable mi g /\
               schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h /\
               w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\x. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) x w)) *
                         g(FST x) * h(SND x)) =
                   Cx c *
                   measure_integral mi
                    (\u. psi(ring_neg (infinite_adele_ring k)
                               (ring_mul (infinite_adele_ring k) u (FST w)),
                             ring_0 (finite_adele_ring(ring_of_integers k))) *
                         g u) *
                   measure_integral nu
                    (\v. psi(ring_0 (infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                               (ring_mul (finite_adele_ring(ring_of_integers k))
                                  v (SND w))) *
                         h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL afp_haar) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `second_countable (infinite_adele_topology (k:A ring)) /\
    second_countable (finite_adele_topology (ring_of_integers k)) /\
    topspace(infinite_adele_topology k) = ring_carrier(infinite_adele_ring k) /\
    topspace(finite_adele_topology(ring_of_integers k)) =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[topological_ring; TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                  TOPOLOGICAL_RING_FINITE_ADELE_RING;
                    DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST w IN ring_carrier(infinite_adele_ring(k:A ring)) /\
    SND w IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `w IN ring_carrier(adele_ring(k:A ring))` THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[adelic_additive_character; adele_ring] o
    check (isc "adelic_additive_character")) THEN
  MATCH_MP_TAC afp_comb THEN
  MAP_EVERY EXISTS_TAC [`infinite_adele_topology (k:A ring)`;
                        `finite_adele_topology(ring_of_integers(k:A
                          ring))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM adele_topology] THEN ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE];
    ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL afp_gcont) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL afp_hcont) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC afp_dom THEN
    EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    MP_TAC(SPEC_ALL afp_gcont) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[adele_ring; PROD_RING;
      IN_CROSS] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_0];
    MATCH_MP_TAC afp_dom THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    MP_TAC(SPEC_ALL afp_hcont) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[adele_ring; PROD_RING;
      IN_CROSS] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_0];
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC afp_split2 THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `w IN ring_carrier(adele_ring(k:A ring))` THEN
    ASM_SIMP_TAC[adele_ring; PROD_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a Schwartz function on the mixed space.          *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_FOURIER_SCHWARTZ =
  (* Local copies of local lemmas of FLT/adelichaar.ml (inside               *)
  (* ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT).                *)
  let ADH_L198_MEAS = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in

  let ADH_L198_RMUL = prove
   (`!(r:A ring) top a.
       topological_ring r top /\ ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a) /\
           homeomorphic_map (top,top) (ring_mul r a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
                  ring_mul r (ring_inv r a) a = ring_1 r /\
                  ring_mul r a (ring_inv r a) = ring_1 r` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
       ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_automorphism; group_isomorphism] THEN
      EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
      REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP]
        THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
                   RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
                     RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace top = ring_carrier (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN `!b:A. b IN ring_carrier r ==> continuous_map (top,top)
      (ring_mul r b)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x.
        (b,x))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID; ETA_AX]
         THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ASM_MESON_TAC[topological_ring]];
      ALL_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]) in

  let ADH_L198_MIXTOP =
    let TRR = prove
     (`topological_ring real_ring euclideanreal`,
      REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
                  REAL_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG)
        THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
      (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
       MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]) in
    prove
     (`!(rpl:I->bool) (cpl:I->bool). topological_ring (mixed_shape_ring
         (rpl:I->bool) (cpl:I->bool)) (mixed_shape_topology (rpl:I->bool)
             (cpl:I->bool))`,
      GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[mixed_shape_ring;
          mixed_shape_topology] THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
      REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; TRR]) in

  let ADH_L198_MIXSC =
    let SCR = prove
     (`second_countable euclideanreal`,
      MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                  TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
        REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
        REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                    CONTINUOUS_MAP_DROP; LIFT_DROP];
        REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
    prove
     (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
         (cpl:I->bool) ==> second_countable (mixed_shape_topology (rpl:I->bool)
             (cpl:I->bool))`,
      X_GEN_TAC `rpl:I->bool` THEN X_GEN_TAC `cpl:I->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                    FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                      REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[mixed_shape_topology] THEN MATCH_MP_TAC
        SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SCR; SECOND_COUNTABLE_EUCLIDEAN]) in

  let ADH_L198_SCALE = prove
   (`!(rpl:I->bool) (cpl:I->bool) m r s.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
           (cpl:I->bool)))
         (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
       &0 < r /\ s IN measure_sets m
       ==> IMAGE (ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                   (RESTRICTION ((rpl:I->bool)) (\v. r),
                    RESTRICTION ((cpl:I->bool)) (\v. Cx r))) s IN
                      measure_sets m /\
           measure_value m (IMAGE (ring_mul (mixed_shape_ring (rpl:I->bool)
               (cpl:I->bool))
                   (RESTRICTION ((rpl:I->bool)) (\v. r),
                    RESTRICTION ((cpl:I->bool)) (\v. Cx r))) s) =
           r pow (CARD((rpl:I->bool)) + 2 *
             CARD((cpl:I->bool))) *
           measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `w:(I->real)#(I->complex) =
      (RESTRICTION ((rpl:I->bool)) (\v. r),
       RESTRICTION ((cpl:I->bool)) (\v. Cx r))` THEN
    SUBGOAL_THEN `ring_unit (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`
        ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[mixed_shape_ring; RING_UNIT_PROD_RING;
        RING_UNIT_PRODUCT_RING] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
        IN_ELIM_THM] THEN
      SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[ring_unit; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]
        THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [EXISTS_TAC `inv r:real` THEN ASM_SIMP_TAC[REAL_MUL_RINV;
         REAL_LT_IMP_NZ];
        EXISTS_TAC `Cx(inv r)` THEN
        ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mixed_shape_ring (rpl:I->bool) (cpl:I->bool)`;
        `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
                   `w:(I->real)#(I->complex)`] ADH_L198_RMUL)
                     THEN
    ASM_REWRITE_TAC[ADH_L198_MIXTOP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group(mixed_shape_ring (rpl:I->bool)
        (cpl:I->bool))`;
                   `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
                   `m:((I->real)#(I->complex))measure_space`;
                   `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`]
                       HAAR_MODULUS)
                     THEN
    ASM_SIMP_TAC[ADH_L198_MIXSC; HAAR_MODULUS_MIXED_SHAPE_MUL] THEN
    DISCH_THEN(MP_TAC o SPEC
      `s:((I->real)#(I->complex))->bool` o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[FST; SND]
      THEN
    SUBGOAL_THEN
     `product ((rpl:I->bool))
        (\v. abs(RESTRICTION ((rpl:I->bool)) (\v. r) v)) =
      product ((rpl:I->bool)) (\v. r) /\
      product ((cpl:I->bool))
        (\v. norm(RESTRICTION ((cpl:I->bool)) (\v. Cx r) v) pow 2) =
      product ((cpl:I->bool)) (\v. r pow 2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_REFL; REAL_LT_IMP_LE;
                   REAL_POW2_ABS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_CONST] THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]) in

  let ADH_L198_PLACES = prove
   (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool)
       ==> ~((rpl:I->bool) UNION (cpl:I->bool) = {})`,
    GEN_TAC THEN SIMP_TAC[mixed_shape_admissible]) in

  let ADH_L198_BOXCPT = prove
   (`!(rpl:I->bool) (cpl:I->bool) r.
       compact_in (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
        {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
             (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
             (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)}`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `{y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
           (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
           (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)} =
      cartesian_product ((rpl:I->bool)) (\v. real_interval[--r,r])
        CROSS
      cartesian_product ((cpl:I->bool)) (\w. cball(vec
        0:complex,r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
                  TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                  TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS;
                COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
                REAL_COMPACT_INTERVAL; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]) in

  let ADH_L198_BOXMEAS = prove
   (`!(rpl:I->bool) (cpl:I->bool) m r.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
           (cpl:I->bool)))
         (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
       &0 < r
       ==> {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           /\
                (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
                (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)}
           IN measure_finite m /\
           measure_value m
            {y | y IN topspace(mixed_shape_topology (rpl:I->bool)
                (cpl:I->bool)) /\
                 (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
                 (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)} =
           r pow (CARD((rpl:I->bool)) + 2 *
             CARD((cpl:I->bool))) *
           measure_value m
            {y | y IN topspace(mixed_shape_topology (rpl:I->bool)
                (cpl:I->bool)) /\
                 (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
                 (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (mixed_shape_topology (rpl:I->bool)
        (cpl:I->bool)) m`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
         /\
               (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= t) /\
               (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= t)}
          IN measure_finite m` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC(prove
       (`!top (m:C measure_space) s.
           radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
        SIMP_TAC[radon_measure])) THEN
      EXISTS_TAC `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)` THEN
      ASM_REWRITE_TAC[ADH_L198_BOXCPT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `m:((I->real)#(I->complex))measure_space`;
       `r:real`; `{y | y IN topspace(mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool)) /\
                 (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
                 (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}`]
       ADH_L198_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        (RESTRICTION ((rpl:I->bool)) (\v. r),
         RESTRICTION ((cpl:I->bool)) (\v. Cx r)) =
      (\y. RESTRICTION ((rpl:I->bool)) (\v. r * FST y v),
           RESTRICTION ((cpl:I->bool)) (\v. Cx r * SND y v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_shape_ring; PROD_RING;
                  PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                    PAIR_EQ] THEN
      SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
      EXISTS_PAIR_THM;
                PAIR_EQ; mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                  o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`x:I->real`; `y:I->complex`] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`RESTRICTION ((rpl:I->bool)) (\v. inv(r:real) * x v)`;
        `RESTRICTION ((cpl:I->bool)) (\v. Cx(inv r) * y
          v)`] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                   COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                     CX_MUL;
                   REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                   COMPLEX_MUL_LID] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `z:I` THEN COND_CASES_TAC THEN
         ASM_SIMP_TAC[];
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]];
      STRIP_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION; REAL_ABS_MUL; COMPLEX_NORM_MUL;
        COMPLEX_NORM_CX] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]) in

  let ADH_L198_POW2 = prove
   (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `&1 + (x:real)` REAL_ARCH_POW2) THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN
    DISJ_CASES_TAC(SPEC `j:num` num_CASES) THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real_pow])
      THEN
     ASM_REAL_ARITH_TAC;
     FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN REWRITE_TAC[LT; real_pow] THEN
     ASM_REAL_ARITH_TAC]) in

  let ADH_L198_SUPF = prove
   (`!(rpl:I->bool) (cpl:I->bool) (y:(I->real)#(I->complex)).
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
       ==> &0 <= sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                     {norm(SND y w) | w IN (cpl:I->bool)}) /\
           (!v. v IN (rpl:I->bool)
                ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                  (rpl:I->bool)} UNION
                                        {norm(SND y w) | w IN
                                          (cpl:I->bool)})) /\
           (!w. w IN (cpl:I->bool)
                ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                  (rpl:I->bool)} UNION
                                         {norm(SND y w) | w IN
                                           (cpl:I->bool)}))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
      FINITE((cpl:I->bool))`
    STRIP_ASSUME_TAC THENL
    [ASM_MESON_TAC[mixed_shape_admissible];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE({abs(FST (y:(I->real)#(I->complex)) v) | v IN
       (rpl:I->bool)} UNION
             {norm(SND y w) | w IN (cpl:I->bool)}) /\
      ~({abs(FST y v) | v IN (rpl:I->bool)} UNION
        {norm(SND y w) | w IN (cpl:I->bool)} = {})`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] ADH_L198_PLACES) THEN
          ASM_REWRITE_TAC[] THEN
        SET_TAC[]];
     ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_SUP_FINITE] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] ADH_L198_PLACES) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
    MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]) in

  let ADH_L198_GEO = prove
   (`!X C M n j.
       &0 <= X /\ &0 <= M /\ (&1 + M) pow n * X <= C /\ &2 pow j <= &2 * (&1 +
         M)
       ==> X <= abs C * &2 pow n * inv(&2 pow n) pow j`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_INV; REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; REAL_MUL_ASSOC] THEN
    SUBGOAL_THEN `&0 < ((&2:real) pow j) pow n` ASSUME_TAC THENL
    [SIMP_TAC[REAL_POW_LT; REAL_LT_POW2]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X:real) * (&2 * (&1 + M)) pow
      n` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
     REWRITE_TAC[REAL_POW_MUL] THEN
     SUBGOAL_THEN `(X:real) * &2 pow n * (&1 + M) pow n = &2 pow n * ((&1 + M)
       pow n * X) /\
                   abs(C:real) * &2 pow n = &2 pow n * abs C` (CONJUNCTS_THEN
                     SUBST1_TAC) THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS]; ASM_REAL_ARITH_TAC]]) in

  let ADH_L198_TERM = prove
   (`!(f:num->real) j. (!i. &0 <= f i) /\ real_summable (from 0) f
       ==> f j <= real_infsum (from 0) f`,
    (* Multivariate/realanalysis.ml *)
    ACCEPT_TAC REAL_TERM_LE_INFSUM) in

  let ADH_L198_MIXINT = prove
   (`!(rpl:I->bool) (cpl:I->bool) m (G:(I->real)#(I->complex)->complex) n C.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
           (cpl:I->bool)))
         (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
       continuous_map (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool),euclidean) G /\
       CARD((rpl:I->bool)) + 2 * CARD((cpl:I->bool)) < n /\
       (!y. y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
            ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                          {norm(SND y w) | w IN (cpl:I->bool)}))
                pow n * norm(G y) <= C)
       ==> measure_integrable m G`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
       THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    MP_TAC(GEN `j:num` (ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `m:((I->real)#(I->complex))measure_space`;
                                `(&2:real) pow j`] ADH_L198_BOXMEAS)) THEN
    ASM_REWRITE_TAC[REAL_LT_POW2] THEN
    ABBREV_TAC `d = CARD((rpl:I->bool)) + 2 *
      CARD((cpl:I->bool))` THEN
    ABBREV_TAC `b = measure_value
      (m:((I->real)#(I->complex))measure_space)
       {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
            (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
            (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}` THEN
    REPEAT DISCH_TAC THEN
  (*STEP*)
    SUBGOAL_THEN `!j. &0 <= abs C * &2 pow n * inv(&2 pow n) pow j` ASSUME_TAC
      THENL
    [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
     REWRITE_TAC[REAL_LE_INV_EQ] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
       REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&2:real) pow n` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`0`; `n:num`; `&2:real`] REAL_POW_MONO_LT) THEN
     ANTS_TAC THENL [CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
       REWRITE_TAC[real_pow]];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!j. measure_real_integrable m
           (\y:(I->real)#(I->complex).
              (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) /\
          measure_real_integral m
           (\y. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2 pow
                j) /\
                  (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) =
          (abs C * &2 pow n * b) * (&2 pow d * inv(&2 pow n)) pow j`
    ASSUME_TAC THENL
    [GEN_TAC THEN
     MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
       `\y:(I->real)#(I->complex).
          (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2 pow
            j) /\
          (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2 pow j)`;
       `abs(C:real) * &2 pow n * inv(&2 pow n) pow j`]
         MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     SUBGOAL_THEN `((&2:real) pow j) pow d = (&2 pow d) pow j` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y:(I->real)#(I->complex).
        real_summable (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0))`
    ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
     EXISTS_TAC `\j. abs(C:real) * &2 pow n * inv(&2 pow n) pow j` THEN
       CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      REWRITE_TAC[REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x <= x`]];
     ALL_TAC] THEN
  (*STEP*)
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\j:num (y:(I->real)#(I->complex)).
          (abs C * &2 pow n * inv(&2 pow n) pow j) *
          (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2
            pow j) /\
              (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2 pow j)
           then &1 else &0)`] MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
      SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_LT_POW2; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
     DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (*STEP*)
    SUBGOAL_THEN `measure_measurable m
      (G:(I->real)#(I->complex)->complex)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC ADH_L198_MEAS THEN EXISTS_TAC `mixed_shape_topology
        (rpl:I->bool) (cpl:I->bool)` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y. y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
          ==> norm((G:(I->real)#(I->complex)->complex) y) <=
              real_infsum (from 0)
               (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                    (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <=
                      &2 pow j) /\
                        (!w. w IN (cpl:I->bool) ==> norm(SND y w)
                          <= &2 pow j)
                     then &1 else &0))`
    ASSUME_TAC THENL
    [X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
     USE_THEN "dec" (MP_TAC o SPEC `y:(I->real)#(I->complex)`)
       THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
       ADH_L198_SUPF) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     ABBREV_TAC `M = sup({abs(FST (y:(I->real)#(I->complex))
       v) |
                          v IN (rpl:I->bool)} UNION
                         {norm(SND y w) | w IN (cpl:I->bool)})` THEN
     STRIP_TAC THEN DISCH_TAC THEN
     MP_TAC(SPEC `M:real` ADH_L198_POW2) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `(abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN (rpl:I->bool) ==>
                          abs(FST (y:(I->real)#(I->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)` THEN
     CONJ_TAC THENL
     [SUBGOAL_THEN `(!v. v IN (rpl:I->bool) ==>
                         abs(FST (y:(I->real)#(I->complex)) v)
                           <= &2 pow j) /\
                    (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                      &2 pow j)`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THENL
      [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC ADH_L198_GEO THEN EXISTS_TAC `M:real` THEN
        ASM_REWRITE_TAC[NORM_POS_LE];
      MP_TAC(ISPECL [`\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN (rpl:I->bool) ==>
                          abs(FST (y:(I->real)#(I->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)`; `j:num`] ADH_L198_TERM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN `measure_real_integrable m
                   (\y.
                     norm((G:(I->real)#(I->complex)->complex)
                       y))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
       `\y. norm((G:(I->real)#(I->complex)->complex) y)`;
       `\y:(I->real)#(I->complex). real_infsum (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0))`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
     ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `lift o (\y.
       norm((G:(I->real)#(I->complex)->complex) y)) =
                    (lift o (norm:complex->real)) o G` SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[]];
     ALL_TAC] THEN
  (*STEP*)
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
                   `G:(I->real)#(I->complex)->complex`; `i:num`]
           MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `lift o (\x.
      (G:(I->real)#(I->complex)->complex) x$i) =
                  (\v:complex. lift(v$i)) o G` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
      THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[LINEAR_LIFT_COMPONENT]) in

  (* Local copies of local lemmas of FLT/adelicpoisson.ml (inside            *)
  (* ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE).                                     *)
  let AP_MIXED_DECAY = prove
   (`!(rpl:I->bool) (cpl:I->bool) g n.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
       ==> ?C. &0 <= C /\
               !x R. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
                   (cpl:I->bool)) /\ &0 <= R /\
                     ((?v. v IN (rpl:I->bool) /\ R <= abs(FST x v)) \/
                      (?v. v IN (cpl:I->bool) /\
                           R <= norm(SND x v)))
                     ==> R pow n * norm(g x) <= C`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
     `d:((I->real)#(I->complex))list->
        (I->real)#(I->complex)->complex` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`[]:((I->real)#(I->complex))list`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:I->real`) THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `sum ((rpl:I->bool) UNION
                     (cpl:I->bool)) (\v. abs((b:I->real)
                       v))` THEN
    ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS; FINITE_UNION] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((b:I->real) v)` THEN
    (CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`{v:I}`;
        `(rpl:I->bool) UNION (cpl:I->bool)`;
        `\v. abs((b:I->real) v)`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
        IN_UNION]])
    THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(FST (x:(I->real)#(I->complex)) v) pow n *
                  norm((g:(I->real)#(I->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:I->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(SND (x:(I->real)#(I->complex)) v) pow n *
                  norm((g:(I->real)#(I->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:I->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]]]) in

  let AP_LINE_BOUND = prove
   (`!(f:real^1->real^2) f' b.
       (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
       ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                   `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[GSYM has_vector_derivative];
        X_GEN_TAC `t:real^1` THEN
        MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN BETA_TAC THEN
          REWRITE_TAC[NORM_MUL; NORM_REAL; GSYM drop] THEN
          GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
      DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]) in

  let AP_MIXED_LINE = prove
   (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                    (I->real)#(I->complex)->complex) e x b.
       (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION ((cpl:I->bool))
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       (!z. z IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
           norm(d [e] z) <= b)
       ==> !t. norm(d [] (RESTRICTION ((rpl:I->bool))
                            (\v. FST x v + t * FST e v),
                          RESTRICTION ((cpl:I->bool))
                            (\v. SND x v + Cx t * SND e v)) - d [] x)
               <= b * abs t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `P = \t. (RESTRICTION ((rpl:I->bool))
                 (\v. FST (x:(I->real)#(I->complex)) v +
                      t * FST (e:(I->real)#(I->complex)) v),
               RESTRICTION ((cpl:I->bool))
                 (\v. SND x v + Cx t * SND e v))` THEN
    SUBGOAL_THEN `!t. (P:real->(I->real)#(I->complex)) t IN
                      ring_carrier(mixed_shape_ring (rpl:I->bool)
                          (cpl:I->bool))` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:real->(I->real)#(I->complex)) (&0) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_RID; ETA_AX] THEN
      UNDISCH_TAC `(x:(I->real)#(I->complex)) IN
                   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`
                       THEN
      SPEC_TAC(`x:(I->real)#(I->complex)`,
               `x:(I->real)#(I->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      SIMP_TAC[RESTRICTION_FIXPOINT; IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t0. ((\t. (d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) []
                     ((P:real->(I->real)#(I->complex))
                        (drop t))) has_vector_derivative
            d [e] (P(drop t0))) (at t0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t0:real^1` THEN
      MP_TAC(ISPECL
       [`\t:real^1. t - t0`;
        `\s:real^1. (d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) []
                     ((P:real->(I->real)#(I->complex))
                           (drop t0 + drop s)):complex`;
        `vec 1:real^1`;
        `(d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) [e]
        ((P:real->(I->real)#(I->complex)) (drop t0)):complex`;
        `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                  REAL_SUB_ADD2] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                       `vec 0:real^1`; `at(t0:real^1)`]
               HAS_VECTOR_DERIVATIVE_SUB) THEN
        BETA_TAC THEN
        REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                    VECTOR_SUB_RZERO];
        FIRST_ASSUM(MP_TAC o SPECL
         [`[]:((I->real)#(I->complex))list`;
          `e:(I->real)#(I->complex)`;
          `(P:real->(I->real)#(I->complex))(drop t0)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
          THEN
        ABS_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "P" THEN
        REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
        SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
        (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL
     [`\t:real^1. (d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) []
                     ((P:real->(I->real)#(I->complex))
                         (drop t)):complex`;
      `\t:real^1. (d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) [e]
                     ((P:real->(I->real)#(I->complex))
                          (drop t)):complex`; `b:real`] AP_LINE_BOUND) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
    ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[]) in

  let AP_MIXED_STEP = prove
   (`!(rpl:I->bool) (cpl:I->bool)
     (d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)) B w0
         w1 v.
       (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION ((cpl:I->bool))
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                (v IN (rpl:I->bool) \/ v IN (cpl:I->bool))
                ==> norm(d l x) <= B l v) /\
       w0 IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ w1 IN
         ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       (v IN (rpl:I->bool) \/ v IN (cpl:I->bool)) /\
       (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
       ==> norm(d [] w1 - d [] w0) <=
           B [(RESTRICTION ((rpl:I->bool)) (\u. if u = v then &1 else
             &0),
              RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v * abs(FST
                w1 v - FST w0 v) +
           B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
              RESTRICTION ((cpl:I->bool)) (\u. if u = v then Cx(&1)
                else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
           B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
              RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii else
                Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `e1:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. if u = v then &1 else &0),
              RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))` THEN
    ABBREV_TAC `e2:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. &0),
              RESTRICTION ((cpl:I->bool)) (\u. if u = v then Cx(&1)
                else Cx(&0)))` THEN
    ABBREV_TAC `e3:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. &0),
              RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii else
                Cx(&0)))` THEN
    ABBREV_TAC `u1:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. FST
        (w0:(I->real)#(I->complex)) u + (FST
          (w1:(I->real)#(I->complex)) v - FST
            (w0:(I->real)#(I->complex)) v) * FST
              (e1:(I->real)#(I->complex)) u),
    RESTRICTION ((cpl:I->bool)) (\u. SND
      (w0:(I->real)#(I->complex)) u + Cx(FST
        (w1:(I->real)#(I->complex)) v - FST
          (w0:(I->real)#(I->complex)) v) * SND
            (e1:(I->real)#(I->complex)) u))` THEN
    ABBREV_TAC `u2:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. FST
        (u1:(I->real)#(I->complex)) u + (Re(SND
          (w1:(I->real)#(I->complex)) v - SND
            (w0:(I->real)#(I->complex)) v)) * FST
              (e2:(I->real)#(I->complex)) u),
    RESTRICTION ((cpl:I->bool)) (\u. SND
      (u1:(I->real)#(I->complex)) u + Cx(Re(SND
        (w1:(I->real)#(I->complex)) v - SND
          (w0:(I->real)#(I->complex)) v)) * SND
            (e2:(I->real)#(I->complex)) u))` THEN
    ABBREV_TAC `u3:(I->real)#(I->complex) = (RESTRICTION
      ((rpl:I->bool)) (\u. FST
        (u2:(I->real)#(I->complex)) u + (Im(SND
          (w1:(I->real)#(I->complex)) v - SND
            (w0:(I->real)#(I->complex)) v)) * FST
              (e3:(I->real)#(I->complex)) u),
    RESTRICTION ((cpl:I->bool)) (\u. SND
      (u2:(I->real)#(I->complex)) u + Cx(Im(SND
        (w1:(I->real)#(I->complex)) v - SND
          (w0:(I->real)#(I->complex)) v)) * SND
            (e3:(I->real)#(I->complex)) u))` THEN
    SUBGOAL_THEN `(e1:(I->real)#(I->complex)) IN
      ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
        (e2:(I->real)#(I->complex)) IN
          ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
                  (e3:(I->real)#(I->complex)) IN
                    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                        /\
                      (u1:(I->real)#(I->complex)) IN
                        ring_carrier(mixed_shape_ring (rpl:I->bool)
                            (cpl:I->bool)) /\
                  (u2:(I->real)#(I->complex)) IN
                    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                        /\
                      (u3:(I->real)#(I->complex)) IN
                        ring_carrier(mixed_shape_ring (rpl:I->bool)
                            (cpl:I->bool))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u3:(I->real)#(I->complex)) = w1`
      SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(w1:(I->real)#(I->complex)) IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))` THEN
      UNDISCH_TAC `!u. ~(u = v) ==> FST
        (w1:(I->real)#(I->complex)) u = FST
          (w0:(I->real)#(I->complex)) u /\
                                    SND w1 u = SND w0 u` THEN
      MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
      SPEC_TAC(`w1:(I->real)#(I->complex)`,`w1:(I->real)#(I->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`y1:I->real`; `y2:I->complex`] THEN
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
      X_GEN_TAC `u:I` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u:I = v` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                  IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
          `e1:(I->real)#(I->complex)`;
            `w0:(I->real)#(I->complex)`;
                   `(B:((I->real)#(I->complex))list->I->
                     real) [e1] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
      (w1:(I->real)#(I->complex)) v - FST
        (w0:(I->real)#(I->complex)) v`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
          `e2:(I->real)#(I->complex)`;
            `u1:(I->real)#(I->complex)`;
                   `(B:((I->real)#(I->complex))list->I->
                     real) [e2] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
      (w1:(I->real)#(I->complex)) v - SND
        (w0:(I->real)#(I->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
          `e3:(I->real)#(I->complex)`;
            `u2:(I->real)#(I->complex)`;
                   `(B:((I->real)#(I->complex))list->I->
                     real) [e3] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
      (w1:(I->real)#(I->complex)) v - SND
        (w0:(I->real)#(I->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[NORM_ARITH
     `!a b c x:real^2 w y z.
        norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
        ==> norm(c - x) <= w + y + z`]) in

  let AP_MIXED_COORD_INDUCT = prove
   (`!(rpl:I->bool) (cpl:I->bool)
     (d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))
         (B:(((I->real)#(I->complex))list->I->real))
      (x1:I->real) (x2:I->complex) y1 y2.
       (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION ((cpl:I->bool))
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                (v IN (rpl:I->bool) \/ v IN (cpl:I->bool))
                ==> norm(d l x) <= B l v) /\
       x1 IN EXTENSIONAL((rpl:I->bool)) /\ x2 IN
         EXTENSIONAL((cpl:I->bool)) /\
       y1 IN EXTENSIONAL((rpl:I->bool)) /\ y2 IN
         EXTENSIONAL((cpl:I->bool))
       ==> !s. FINITE s
               ==> s SUBSET ((rpl:I->bool) UNION
                 (cpl:I->bool))
               ==> norm(d [] (RESTRICTION ((rpl:I->bool)) (\u. if u IN
                 s then y1 u else x1 u),
           RESTRICTION ((cpl:I->bool)) (\u. if u IN s then y2 u else
             x2 u)) - d [] (x1,x2)) <=
                   sum s (\v. B [(RESTRICTION ((rpl:I->bool)) (\u. if u
                     = v then &1 else &0),
                 RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v *
                   abs(y1 v - x1 v) +
               B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then
                   Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
               B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii
                   else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
      ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
       `!s (f:B->C). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
      REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:I`; `s:I->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
          `(B:(((I->real)#(I->complex))list->I->real))`;
      `(RESTRICTION ((rpl:I->bool)) (\u. if u IN
        (s:I->bool) then (y1:I->real) u else x1 u),
           RESTRICTION ((cpl:I->bool)) (\u. if u IN
             (s:I->bool) then (y2:I->complex) u else x2 u))`;
      `(RESTRICTION ((rpl:I->bool)) (\u. if u IN (v INSERT
        (s:I->bool)) then (y1:I->real) u else x1 u),
           RESTRICTION ((cpl:I->bool)) (\u. if u IN (v INSERT
             (s:I->bool)) then (y2:I->complex) u else x2 u))`;
               `v:I`] AP_MIXED_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
         REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
          REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_REWRITE_TAC[GSYM IN_UNION];
        X_GEN_TAC `u:I` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
      ALL_TAC] THEN
    REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
    SUBGOAL_THEN `(if v IN (rpl:I->bool) then (y1:I->real) v
      else ARB) -
                  (if v IN (rpl:I->bool) then x1 v else ARB) = y1 v -
                    x1 v /\
                  (if v IN (cpl:I->bool) then
                    (y2:I->complex) v else ARB) -
                  (if v IN (cpl:I->bool) then x2 v else ARB) = y2 v
                    - x2 v`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SMT_TAC[NORM_ARITH
     `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                         ==> norm(c - a) <= p + q`]) in

  let AP_MIXED_COORD = prove
   (`!(rpl:I->bool) (cpl:I->bool) g.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
       ==> ?b1 b2 b3.
             !x y. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
                 (cpl:I->bool)) /\ y IN
               ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                   ==> norm(g y - g x) <=
                       sum ((rpl:I->bool) UNION (cpl:I->bool))
                        (\v. b1 v * abs(FST y v - FST x v) +
                             b2 v * abs(Re(SND y v - SND x v)) +
                             b3 v * abs(Im(SND y v - SND x v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`
          STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
      FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_shape_ring
        (rpl:I->bool) (cpl:I->bool)) /\
                      (v IN (rpl:I->bool) \/ v IN
                        (cpl:I->bool))
                      ==>
                        norm((d:(((I->real)#(I->complex))list->
                          (I->real)#(I->complex)->complex)) l x)
                            <= b`
    MP_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
       `v:I`] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`l:((I->real)#(I->complex))list`; `0`; `v:I`])
          THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
        `(B:(((I->real)#(I->complex))list->I->real))`)]
          THEN
    MAP_EVERY EXISTS_TAC
     [`\v:I.
       (B:(((I->real)#(I->complex))list->I->real))
         [(RESTRICTION ((rpl:I->bool)) (\u. if u = v then &1 else &0),
                   RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v`;
      `\v:I.
        (B:(((I->real)#(I->complex))list->I->real))
          [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                   RESTRICTION ((cpl:I->bool)) (\u. if u = v then
                     Cx(&1) else Cx(&0)))] v`;
      `\v:I.
        (B:(((I->real)#(I->complex))list->I->real))
          [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                   RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii
                     else Cx(&0)))] v`] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x1:I->real`; `x2:I->complex`;
                         `y1:I->real`; `y2:I->complex`] THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
                IN_UNIV] THEN
    DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
               CONJUNCTS) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
          `(B:(((I->real)#(I->complex))list->I->real))`;
                   `x1:I->real`; `x2:I->complex`;
                   `y1:I->real`; `y2:I->complex`]
           AP_MIXED_COORD_INDUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(rpl:I->bool) UNION (cpl:I->bool)`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
    (SUBGOAL_THEN
      `(RESTRICTION ((rpl:I->bool))
         (\u. if u IN (rpl:I->bool) UNION (cpl:I->bool)
              then (y1:I->real) u else x1 u),
        RESTRICTION ((cpl:I->bool))
         (\u. if u IN (rpl:I->bool) UNION (cpl:I->bool)
              then (y2:I->complex) u else x2 u)) = (y1,y2)`
      (fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
     MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
      `!(s:B->bool) (f:B->C) g.
         g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
         ==> RESTRICTION s f = g`) THEN
     ASM_SIMP_TAC[IN_UNION])) in

  let AP_PROJ_CONT = prove
   (`!(s:K->bool) (top:A topology) v.
       ARB IN topspace top
       ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:K) IN s` THENL
     [MP_TAC(ISPECL [`(\v:K. top:A topology)`; `s:K->bool`; `v:K`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:K->A. ARB:A)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
      ASM_MESON_TAC[IN]]) in

  let AP_MIXED_CONTINUOUS = prove
   (`!(rpl:I->bool) (cpl:I->bool) (g:(I->real)#(I->complex)->complex).
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
       ==> continuous_map (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool),euclidean) g`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AP_MIXED_COORD) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:I->real`
     (X_CHOOSE_THEN `b2:I->real`
      (X_CHOOSE_THEN `b3:I->real` ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `FINITE((rpl:I->bool) UNION (cpl:I->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible; FINITE_UNION;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclideanreal)
         (\y:(I->real)#(I->complex). FST y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:(I->real)#(I->complex). FST y v) =
                    (\z. z v) o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology ((rpl:I->bool)) (\v. euclideanreal)`
         THEN
      REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
        IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclidean)
         (\y:(I->real)#(I->complex). SND y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:(I->real)#(I->complex). SND y v) =
                    (\z. z v) o SND` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology ((cpl:I->bool))
          (\v. (euclidean:(complex)topology))` THEN
      REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:I x:(I->real)#(I->complex).
        continuous_map (mixed_shape_topology (rpl:I->bool)
            (cpl:I->bool),euclideanreal)
          (\y. (SND y v - SND x v)$1) /\
        continuous_map (mixed_shape_topology (rpl:I->bool)
            (cpl:I->bool),euclideanreal)
          (\y. (SND y v - SND x v)$2)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclidean)
         (\y:(I->real)#(I->complex).
            SND y v - SND (x:(I->real)#(I->complex)) v)`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(I->real)#(I->complex).
        continuous_map (mixed_shape_topology (rpl:I->bool)
            (cpl:I->bool),euclideanreal)
         (\y. sum ((rpl:I->bool) UNION (cpl:I->bool))
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND x v)) +
                    b3 v * abs(Im(SND y v - SND x v))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:I` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
    REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_MIXED_SHAPE]
      THEN
    X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{y | y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
           sum ((rpl:I->bool) UNION (cpl:I->bool))
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND
                      (x:(I->real)#(I->complex)) v)) +
                    b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`)
       THEN
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                  TOPSPACE_MIXED_SHAPE] THEN
      SMT_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
        IM_CX;
                      REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
      REWRITE_TAC[IN_ELIM_THM; dist] THEN
      X_GEN_TAC `y:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
      ASM_SIMP_TAC[]]) in

  let AP_POW_DECAY_ARITH = prove
   (`!(M:real) a C0 C1 n.
       &0 <= M /\ &0 <= a /\ a <= C0 /\ M pow n * a <= C1 /\ &0 <= C1
       ==> (&1 + M) pow n * a <= &2 pow n * (C0 + C1)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * max (&1) M) pow n * (a:real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
      ASM_CASES_TAC `(M:real) <= &1` THENL
       [ASM_SIMP_TAC[REAL_ARITH `(M:real) <= &1 ==> max (&1) M = &1`;
         REAL_POW_ONE] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `~((M:real) <= &1) ==> max (&1) M = M`] THEN
        ASM_REAL_ARITH_TAC]]) in

  let AP_MIXED_SUP_DECAY = prove
   (`!(rpl:I->bool) (cpl:I->bool) (g:(I->real)#(I->complex)->complex) n.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
       ==> ?C. !y. y IN topspace(mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool))
                   ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                     UNION
                                 {norm(SND y w) | w IN (cpl:I->bool)}))
                       pow n * norm(g y) <= C`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
    ASM_CASES_TAC
     `(rpl:I->bool) = {} /\ (cpl:I->bool) = {}`
       THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNION_EMPTY] THEN
      EXISTS_TAC `(&1 + sup {}) pow n *
                  norm((g:(I->real)#(I->complex)->complex)
                         ((\v:I. ARB:real),(\v:I. ARB:complex)))`
                           THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`y1:I->real`; `y2:I->complex`] THEN
      ASM_REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                      cartesian_product; IN_ELIM_THM; NOT_IN_EMPTY;
                      REWRITE_RULE[IN] IN_EXTENSIONAL;
                      REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `y1 = (\v:I. ARB:real) /\ y2 = (\v:I.
        ARB:complex)`
       (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE((rpl:I->bool)) /\ FINITE((cpl:I->bool))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
                   `g:(I->real)#(I->complex)->complex`; `0`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d0"))) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
                   `g:(I->real)#(I->complex)->complex`; `n:num`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d1"))) THEN
    EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
    X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `{abs(FST (y:(I->real)#(I->complex)) v) |
                   v IN (rpl:I->bool)} UNION
                  {norm(SND y w) | w IN (cpl:I->bool)}` SUP_FINITE)
                    THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                   IMAGE_EQ_EMPTY];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC AP_POW_DECAY_ARITH THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
     [(USE_THEN "d0" (MP_TAC o SPECL
        [`y:(I->real)#(I->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL]);
      (USE_THEN "d0" (MP_TAC o SPECL
        [`y:(I->real)#(I->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL])]) in

  (* The helpers of the theorem.                                             *)
  let REAL_POW_MUL_LE_POW_ADD = prove
   (`!a:real b n. &0 <= a /\ &0 <= b
             ==> a pow n * b <= a pow (n + 1) + b pow (n + 1)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; real_pow] THEN
    MP_TAC(SPECL [`a:real`; `(a:real) pow n`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`b:real`; `(b:real) pow n`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN
    DISJ_CASES_TAC(REAL_ARITH `a:real <= b \/ b <= a`) THENL
     [MP_TAC(SPECL [`(a:real) pow n`; `(b:real) pow n`; `b:real`]
       REAL_LE_RMUL) THEN
      ASM_SIMP_TAC[REAL_POW_LE2];
      MP_TAC(SPECL [`(a:real) pow n`; `b:real`; `a:real`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_POW_LE]] THEN
    REAL_ARITH_TAC) in

  let ITLIST_CMUL_HAS_VECTOR_DERIVATIVE = prove
   (`!(d:(B)list->C->complex) (p:real^1->C) a x.
       (!l. ((\t. d l (p t)) has_vector_derivative d (CONS a l) x) (at (vec 0)))
       ==> !L. ((\t. ITLIST (\q s. Cx(FST q) * d (SND q) (p t) + s) L (Cx(&0)))
            has_vector_derivative
            ITLIST (\q s. Cx(FST q) * d (SND q) x + s)
                   (MAP (\q. FST q,CONS a (SND q)) L) (Cx(&0))) (at (vec 0))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC[ITLIST; MAP; GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[ITLIST; MAP] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]) in

  let ITLIST_CMUL_NORM_BOUND = prove
   (`!(d:(B)list->C->complex) (s:real) (x:C) (B:(B)list->real).
       &0 <= s /\ (!l. s * norm(d l x) <= B l)
       ==> !L. s * norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r) L (Cx(&0)))
               <= ITLIST (\q r. abs(FST q) * B (SND q) + r) L (&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC[ITLIST; COMPLEX_NORM_0; REAL_MUL_RZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[ITLIST] THEN BETA_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `s * (abs(FST(h:real#(B)list)) * norm((d:(B)list->C->complex) (SND h) x) +
           norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r)
                       (t:(real#(B)list)list) (Cx(&0))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(a:complex) = b ==> norm(a + y) <= b + norm y`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
      REWRITE_TAC[REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `s * (a * b):real = a * (s * b)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]) in

  let CX_AFFINE_HAS_VECTOR_DERIVATIVE = prove
   (`!c r. ((\t. Cx(c + drop t * r)) has_vector_derivative Cx r) (at (vec 0))`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\x:real^1 y:complex. drop x % y`; `\t:real^1. t`;
                   `\t:real^1. Cx r`; `vec 1:real^1`; `vec 0:complex`;
                   `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    BETA_TAC THEN
    REWRITE_TAC[BILINEAR_DROP_MUL; HAS_VECTOR_DERIVATIVE_ID;
                HAS_VECTOR_DERIVATIVE_CONST] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_ADD o
      CONJ (ISPECL [`Cx c`; `at(vec 0:real^1)`]
        HAS_VECTOR_DERIVATIVE_CONST)) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_LID; VECTOR_ADD_LID] THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_ADD; CX_MUL]) in

  let MIXED_TRACE_PATH = prove
   (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) a e t.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
     ==> sum ((rpl:I->bool)) (\v. FST (RESTRICTION
       ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
           ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * SND e v)) =
         (sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) +
           drop t * (sum ((rpl:I->bool)) (\v. FST a v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC(REAL_ARITH `a:real = a1 + t * a2 /\ b = b1 + t * b2
                             ==> a + b = (a1 + b1) + t * (a2 + b2)`) THEN
    ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; RE_ADD; GSYM COMPLEX_MUL_ASSOC;
      RE_MUL_CX] THEN
    REAL_ARITH_TAC) in

  let MIXED_PATH_AT_0 = prove
   (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) a.
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop (vec
       0:real^1) * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop (vec
            0:real^1)) * SND a v)) = x`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING] THEN
    REWRITE_TAC[IN_CROSS; IN_CARTESIAN_PRODUCT; FST; SND; DROP_VEC;
                REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID; PAIR_EQ; ETA_AX] THEN
    SIMP_TAC[RESTRICTION_FIXPOINT] THEN REWRITE_TAC[IN] THEN MESON_TAC[]) in

  let MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE = prove
   (`!(rpl:I->bool) (cpl:I->bool)
     (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) e l a x.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     a IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     (!l. ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t
       * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v))) has_vector_derivative d (CONS a l) x) (at (vec 0)))
     ==> ((\t. Cx(sum ((rpl:I->bool)) (\v. FST (RESTRICTION
       ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
           ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * SND e v))) * d l (RESTRICTION ((rpl:I->bool)) (\v.
                FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)))
          has_vector_derivative
          Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
           (CONS a l) x + Cx(sum ((rpl:I->bool)) (\v. FST a v * FST e
             v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v))) * d
           l x) (at (vec 0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`;
       `\t. Cx(sum ((rpl:I->bool)) (\v. FST (RESTRICTION
         ((rpl:I->bool)) (\v. FST
           (x:(I->real)#(I->complex)) v + drop t * FST
             (a:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * FST (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
           ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v)) v * SND e v)))`;
       `\t.
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
             (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v))`;
       `Cx(sum ((rpl:I->bool)) (\v. FST
         (a:(I->real)#(I->complex)) v * FST
           (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)))`;
       `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) (CONS
           a l) x`; `vec 0:real^1`]
      HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; MIXED_PATH_AT_0; MIXED_TRACE_PATH;
                 CX_AFFINE_HAS_VECTOR_DERIVATIVE; DROP_VEC; REAL_MUL_LZERO;
                 REAL_ADD_RID]) in

  let REAL_POW_MUL_DECAY_STEP = prove
   (`!S:real A N b0 b1 n.
       &0 <= S /\ &0 <= A /\ &0 <= N /\
       S pow (n + 1) * N <= b0 /\ A pow (n + 1) * N <= b1
       ==> S pow n * A * N <= b0 + b1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`S:real`; `A:real`; `n:num`] REAL_POW_MUL_LE_POW_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(S:real) pow n * A`; `(S:real) pow (n + 1) + A pow (n + 1)`;
      `N:real`]
      REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in

  let MIXED_TRACE_MUL_DECAY = prove
   (`!(rpl:I->bool) (cpl:I->bool)
     (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) e
         (s:(I->real)#(I->complex)->real) l n.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     (!x. &0 <= s x) /\
     (!m. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)) ==> s x pow m * norm(d
       l x) <= b) /\
     (!m w. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool))
                ==> (w IN (rpl:I->bool)
                     ==> abs(FST x w) pow m * norm(d l x) <= b) /\
                    (w IN (cpl:I->bool)
                     ==> norm(SND x w) pow m * norm(d l x) <= b))
     ==> ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                 ==> s x pow n * norm(Cx(sum ((rpl:I->bool)) (\v. FST
                   x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
           l x) <= b`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (MP_TAC o SPEC `n + 1`) (MP_TAC o SPEC `n + 1`)))) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:I->real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `sum ((rpl:I->bool))
                  (\w. abs(FST (e:(I->real)#(I->complex)) w) *
                    (b0 + B w)) +
                sum ((cpl:I->bool))
                  (\w. &2 * norm(SND e w) * (b0 + B w))` THEN
    X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ABBREV_TAC `N =
      norm((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
          x)` THEN
    SUBGOAL_THEN `&0 <= N:real` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `s (x:(I->real)#(I->complex)) pow n * (sum
       ((rpl:I->bool)) (\w. abs(FST
         (e:(I->real)#(I->complex)) w) * abs(FST
           (x:(I->real)#(I->complex)) w)) +
        sum ((cpl:I->bool)) (\w. &2 * norm(SND e w) * norm(SND x
          w))) * N` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `abs (a:real) <= c /\ abs b <= d ==> abs(a + b)
        <= c + d`) THEN
      CONJ_TAC THEN MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:I` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THENL
       [REAL_ARITH_TAC;
        MP_TAC(SPEC `SND (x:(I->real)#(I->complex)) w * SND
          (e:(I->real)#(I->complex)) w`
            COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB] THEN
    ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:I`;
      `x:(I->real)#(I->complex)`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THENL
     [MP_TAC(SPECL [`s (x:(I->real)#(I->complex)):real`;
       `abs(FST (x:(I->real)#(I->complex)) w)`; `N:real`;
                    `b0:real`; `(B:I->real) w`; `n:num`]
                   REAL_POW_MUL_DECAY_STEP);
      MP_TAC(SPECL [`s (x:(I->real)#(I->complex)):real`;
        `norm(SND (x:(I->real)#(I->complex)) w)`; `N:real`;
                    `b0:real`; `(B:I->real) w`; `n:num`]
                   REAL_POW_MUL_DECAY_STEP)] THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`abs(FST (e:(I->real)#(I->complex)) w)`;
                    `s (x:(I->real)#(I->complex)) pow n *
                      abs(FST x w) * N`;
                    `b0 + (B:I->real) w`] REAL_LE_LMUL);
      MP_TAC(SPECL [`&2 * norm(SND (e:(I->real)#(I->complex))
        w)`;
                    `s (x:(I->real)#(I->complex)) pow n *
                      norm(SND x w) * N`;
                    `b0 + (B:I->real) w`] REAL_LE_LMUL)] THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_LE_MUL; REAL_POS] THEN
    REAL_ARITH_TAC) in

  let MIXED_SCHWARTZ_LINEAR_MUL = prove
   (`!(rpl:I->bool) (cpl:I->bool) g e.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
         (rpl:I->bool) (cpl:I->bool) g /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
          (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
                  sum ((cpl:I->bool))
                      (\v. &2 * Re(SND x v * SND e v))) * g x)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN
        `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
            STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    MP_TAC(prove_recursive_functions_exist list_RECURSION
     `(tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
         complex))list)list) [] = [] /\
      (!a l. tw (CONS a l) =
             CONS (sum ((rpl:I->bool)) (\v. FST
               (a:(I->real)#(I->complex)) v * FST
                 (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)),l)
                  (MAP (\q. FST q,CONS a (SND q)) (tw l)))`) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
          complex))list)list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!s:(I->real)#(I->complex)->real.
        (!x. &0 <= s x) ==>
        (!l m. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
            (cpl:I->bool)) ==> s x pow m *
          norm((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
              complex) l x) <= b)
        ==> !l n. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
            (cpl:I->bool))
                          ==> s x pow n * norm(Cx(sum ((rpl:I->bool))
                            (\v. FST x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
           l x + ITLIST (\q r. Cx(FST q) * d (SND q) x + r) (tw l) (Cx(&0))) <=
             b`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "sdec") THEN
      MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
        `n:num`] THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
        `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
            `e:(I->real)#(I->complex)`;
              `s:(I->real)#(I->complex)->real`;
                     `l:((I->real)#(I->complex))list`; `n:num`]
                       MIXED_TRACE_MUL_DECAY) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real`)] THEN
      USE_THEN "sdec" (MP_TAC o GEN
        `l:((I->real)#(I->complex))list` o SPECL
          [`l:((I->real)#(I->complex))list`; `n:num`]) THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC
        `B:((I->real)#(I->complex))list->real`) THEN
      EXISTS_TAC `b1 + ITLIST (\q r. abs(FST q) *
        (B:((I->real)#(I->complex))list->real) (SND q) + r)
                         ((tw:((I->real)#(I->complex))list->
                           (real#((I->real)#(I->complex))list)list) l) (&0)`
                               THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
        [`d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
            `(s:(I->real)#(I->complex)->real) x pow n`;
              `x:(I->real)#(I->complex)`;
                     `B:((I->real)#(I->complex))list->real`]
                       ITLIST_CMUL_NORM_BOUND) THEN
      ASM_SIMP_TAC[REAL_POW_LE] THEN
      DISCH_THEN(MP_TAC o SPEC
        `(tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
            complex))list)list) l`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`)
        THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(&0:real) <= c /\ c * norm(a + z:complex) <= c * norm a + c * norm z
        ==> c * norm a <= b1 ==> c * norm z <= b2 ==> c * norm(a + z) <= b1 +
          b2`) THEN
      ASM_SIMP_TAC[REAL_POW_LE; GSYM REAL_ADD_LDISTRIB; REAL_LE_LMUL;
        NORM_TRIANGLE];
      ALL_TAC] THEN
    EXISTS_TAC `\l x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) *
           (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
               x + ITLIST (\q r. Cx(FST q) * d
               (SND q) x + r)
                 ((tw:((I->real)#(I->complex))list->(real#
                   ((I->real)#(I->complex))list)list) l)
                     (Cx(&0))` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[ITLIST; COMPLEX_ADD_RID];
      MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
        `a:(I->real)#(I->complex)`;
          `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ITLIST] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
      REWRITE_TAC[COMPLEX_ADD_ASSOC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
          MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE) THEN ASM_SIMP_TAC[];
        MP_TAC(BETA_RULE(ISPECL
          [`d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
              `\t:real^1. (RESTRICTION
              ((rpl:I->bool)) (\v. FST
                (x:(I->real)#(I->complex)) v + drop t * FST
                  (a:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND a v))`;
                                 `a:(I->real)#(I->complex)`;
                                   `x:(I->real)#(I->complex)`]
                                ITLIST_CMUL_HAS_VECTOR_DERIVATIVE)) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
        `n:num`; `v:I`] THEN
      (let getb1 =
         FIRST_ASSUM(MP_TAC o
            REWRITE_RULE[REAL_ABS_POS] o BETA_RULE o
            SPEC `\x:(I->real)#(I->complex). abs(FST x v)`) THEN
         ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real` o
                                          SPECL
                                            [`l:((I->real)#(I->complex))list`;
                                                `n:num`])]
       and getb2 =
         FIRST_ASSUM(MP_TAC o
            REWRITE_RULE[NORM_POS_LE] o BETA_RULE o
            SPEC `\x:(I->real)#(I->complex). norm(SND x
              v)`) THEN
         ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b2:real` o
                                          SPECL
                                            [`l:((I->real)#(I->complex))list`;
                                                `n:num`])] in
       (ASM_CASES_TAC `(v:I) IN (rpl:I->bool)` THEN
        ASM_CASES_TAC `(v:I) IN (cpl:I->bool)`) THENL
        [ASM_REWRITE_TAC[] THEN getb1 THEN getb2 THEN
         EXISTS_TAC `max (b1:real) b2` THEN ASM_SIMP_TAC[REAL_LE_MAX];
         ASM_REWRITE_TAC[] THEN getb1 THEN EXISTS_TAC `b1:real` THEN
         ASM_SIMP_TAC[];
         ASM_REWRITE_TAC[] THEN getb2 THEN EXISTS_TAC `b2:real` THEN
         ASM_SIMP_TAC[];
         ASM_REWRITE_TAC[] THEN MESON_TAC[]])]) in

  let MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
   (`!(rpl:I->bool) (cpl:I->bool) mu g.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
                  (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
     mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
     ==> continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclidean) g /\
         measure_integrable mu g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[AP_MIXED_CONTINUOUS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `g:(I->real)#(I->complex)->complex`;
                   `CARD((rpl:I->bool)) + 2 *
                     CARD((cpl:I->bool)) + 1`]
                       AP_MIXED_SUP_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MATCH_MP_TAC ADH_L198_MIXINT THEN
    MAP_EVERY EXISTS_TAC [`rpl:I->bool`; `cpl:I->bool`; `CARD((rpl:I->bool)) + 2
      * CARD((cpl:I->bool)) + 1`; `C:real`] THEN
    ASM_SIMP_TAC[AP_MIXED_CONTINUOUS] THEN ARITH_TAC) in

  let MIXED_PATH_RING_ADD = prove
   (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) e t.
       x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       ==> (RESTRICTION ((rpl:I->bool)) (\v. drop t * FST e v),
            RESTRICTION ((cpl:I->bool))
              (\v. Cx(drop t) * SND e v)) IN ring_carrier(mixed_shape_ring
                  (rpl:I->bool) (cpl:I->bool)) /\
           (RESTRICTION ((rpl:I->bool))
              (\v. FST x v + drop t * FST e v),
            RESTRICTION ((cpl:I->bool))
              (\v. SND x v + Cx(drop t) * SND e v)) =
           ring_add (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
            (RESTRICTION ((rpl:I->bool)) (\v. drop t * FST e v),
             RESTRICTION ((cpl:I->bool))
               (\v. Cx(drop t) * SND e v)) x`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
                IN_CROSS; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ;
                cartesian_product; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:I` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_SYM; COMPLEX_ADD_SYM]) in

  let VECTOR_DERIVATIVE_CONVEX_BOUND = prove
   (`!(f:real^1->real^2) f' s b.
       convex s /\
       (!t. t IN s ==> (f has_vector_derivative f' t) (at t)) /\
       (!t. t IN s ==> norm(f' t) <= b)
       ==> !u t. u IN s /\ t IN s ==> norm(f t - f u) <= b * norm(t - u)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^1->real^2`; `f':real^1->real^2`; `s:real^1->bool`;
      `b:real`]
      VECTOR_DIFFERENTIABLE_BOUND) THEN
    ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_AT_WITHIN]) in

  let MIXED_PATH_HAS_VECTOR_DERIVATIVE = prove
   (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                    (I->real)#(I->complex)->complex) l e x t0.
       (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION ((cpl:I->bool))
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                        (\v. FST x v + drop t * FST e v),
                      RESTRICTION ((cpl:I->bool))
                        (\v. SND x v + Cx(drop t) * SND e v)))
            has_vector_derivative
            d (CONS e l) (RESTRICTION ((rpl:I->bool))
                            (\v. FST x v + drop t0 * FST e v),
                          RESTRICTION ((cpl:I->bool))
                            (\v. SND x v + Cx(drop t0) * SND e v))) (at t0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. t - t0`;
      `\s:real^1. (d:((I->real)#(I->complex))list->
                   (I->real)#(I->complex)->complex) l
         (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 (drop (t0:real^1) + drop s) *
                 FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t0 + drop s) * SND e v))`;
      `vec 1:real^1`;
      `(d:((I->real)#(I->complex))list->
           (I->real)#(I->complex)->complex) (CONS e l)
         (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop (t0:real^1) *
                 FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t0) * SND e v))`;
      `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                REAL_SUB_ADD2] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                     `vec 0:real^1`; `at(t0:real^1)`]
             HAS_VECTOR_DERIVATIVE_SUB) THEN
      BETA_TAC THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                  VECTOR_SUB_RZERO];
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`l:((I->real)#(I->complex))list`;
        `e:(I->real)#(I->complex)`;
        `(RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop (t0:real^1) *
                 FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t0) * SND e v))`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                        REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                        cartesian_product; IN_ELIM_THM; IN_UNIV;
                        REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)]) in

  let MIXED_SUP_SET_IMAGE = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       DISJOINT (rpl:I->bool) (cpl:I->bool) ==>
       !(y:(I->real)#(I->complex)).
        {abs(FST y v) | v IN (rpl:I->bool)} UNION
        {norm(SND y w) | w IN (cpl:I->bool)} =
        IMAGE (\i. if i IN (rpl:I->bool) then abs(FST y i)
                   else norm(SND y i))
              ((rpl:I->bool) UNION (cpl:I->bool))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER;
        NOT_IN_EMPTY] THEN
    DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `z:real` THEN EQ_TAC THENL
     [STRIP_TAC THENL [EXISTS_TAC `v:I`; EXISTS_TAC `w:I`] THEN
      ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `(i:I) IN (rpl:I->bool)` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]]) in

  let MIXED_SUP_CONTINUOUS = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
       ==> continuous_map (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool),euclideanreal)
            (\y:(I->real)#(I->complex).
               sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                   {norm(SND y w) | w IN (cpl:I->bool)}))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[mixed_shape_admissible];
      ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT (rpl:I->bool) (cpl:I->bool)`
      (fun th -> REWRITE_TAC[MATCH_MP MIXED_SUP_SET_IMAGE th]) THENL
    [ASM_MESON_TAC[mixed_shape_admissible]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
      `\(y:(I->real)#(I->complex)) (i:I).
         if i IN (rpl:I->bool) then abs(FST y i)
         else norm(SND y i)`;
      `(rpl:I->bool) UNION (cpl:I->bool)`]
     CONTINUOUS_MAP_SUP) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(i:I) IN (rpl:I->bool)` THEN
    ASM_REWRITE_TAC[mixed_shape_topology] THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
      REWRITE_TAC[CONTINUOUS_MAP_OF_FST] THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`(\v. euclideanreal):I->real topology`;
                     `(rpl:I->bool)`; `i:I`]
             CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`(\v. euclidean):I->complex topology`;
                     `(cpl:I->bool)`; `i:I`]
             CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]]) in

  let MIXED_SUP_POW_INV_INTEGRABLE = prove
   (`!(rpl:I->bool) (cpl:I->bool) mu n K.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
           (cpl:I->bool)))
                    (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
       CARD((rpl:I->bool)) + 2 * CARD((cpl:I->bool)) < n
       ==> measure_real_integrable mu
            (\y:(I->real)#(I->complex).
               K * inv((&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                                 UNION
                                 {norm(SND y w) | w IN (cpl:I->bool)}))
                       pow n))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rpl:I->bool`; `cpl:I->bool`; `mu:((I->real)#(I->complex))measure_space`;
      `\y:(I->real)#(I->complex).
         Cx((K:real) *
            inv((&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                          UNION
                          {norm(SND y w) | w IN (cpl:I->bool)}))
                pow (n:num)))`;
      `n:num`; `abs(K:real)`] ADH_L198_MIXINT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; MIXED_SUP_CONTINUOUS];
          X_GEN_TAC `y:(I->real)#(I->complex)` THEN
          DISCH_TAC THEN MATCH_MP_TAC REAL_POW_NZ THEN
          MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> ~(&1 + s = &0)`) THEN
          MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
              `y:(I->real)#(I->complex)`]
                 ADH_L198_SUPF) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
               ADH_L198_SUPF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        ABBREV_TAC
         `s = sup({abs(FST (y:(I->real)#(I->complex)) v) |
                   v IN (rpl:I->bool)} UNION
                  {norm(SND y w) | w IN (cpl:I->bool)})` THEN
        REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_INV;
          REAL_ABS_POW] THEN
        ASM_SIMP_TAC[REAL_ARITH `(&0:real) <= s ==> abs(&1 + s) = &1 + s`] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `a * (b * c) = b * (a * c):real`] THEN
        ASM_SIMP_TAC[REAL_MUL_RINV; REAL_POW_NZ; REAL_MUL_RID; REAL_LE_REFL;
                     REAL_ARITH `(&0:real) <= s ==> ~(&1 + s = &0)`]];
      REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                  GSYM IM_DEF; RE_CX; IM_CX] THEN
      SIMP_TAC[]]) in

  let MIXED_PATH_SUP_LE = prove
   (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) y e s.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ abs s <= &1 /\
       (!v. v IN (rpl:I->bool) ==> FST y v = FST x v + s * FST e v) /\
       (!w. w IN (cpl:I->bool)
            ==> SND y w = SND x w + Cx s * SND e w)
       ==> &1 + sup({abs(FST x v) | v IN (rpl:I->bool)} UNION
                    {norm(SND x w) | w IN (cpl:I->bool)}) <=
           (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                     {norm(SND y w) | w IN (cpl:I->bool)})) *
           (&1 + sup({abs(FST e v) | v IN (rpl:I->bool)} UNION
                     {norm(SND e w) | w IN (cpl:I->bool)}))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
           ADH_L198_SUPF) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `e:(I->real)#(I->complex)`]
           ADH_L198_SUPF) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `Sy = sup({abs(FST (y:(I->real)#(I->complex)) v) |
                v IN (rpl:I->bool)} UNION
               {norm(SND y w) | w IN (cpl:I->bool)})` THEN
    ABBREV_TAC
     `Se = sup({abs(FST (e:(I->real)#(I->complex)) v) |
                v IN (rpl:I->bool)} UNION
               {norm(SND e w) | w IN (cpl:I->bool)})` THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `sx <= sy + se /\ (&0:real) <= sy * se ==> &1 + sx <= (&1 + sy) * (&1 +
       se)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[mixed_shape_admissible];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE({abs(FST (x:(I->real)#(I->complex)) v) | v IN
         (rpl:I->bool)} UNION
               {norm(SND x w) | w IN (cpl:I->bool)}) /\
      ~({abs(FST x v) | v IN (rpl:I->bool)} UNION
        {norm(SND x w) | w IN (cpl:I->bool)} = {})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] ADH_L198_PLACES) THEN
            ASM_REWRITE_TAC[] THEN
        SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_SUP_LE_FINITE] THEN
    SUBGOAL_THEN `(!a b. abs a <= b ==> abs(s * a) <= b) /\
                  (!z b. norm z <= b ==> norm(Cx s * z) <= b)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 * b:real` THEN
      (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL]]) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `z:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `abs(FST (y:(I->real)#(I->complex)) v) <= Sy /\
        abs(s * FST (e:(I->real)#(I->complex)) v) <= Se /\
        FST y v = FST (x:(I->real)#(I->complex)) v +
                  s * FST e v`
      MP_TAC THENL [ASM_SMT_TAC[]; REAL_ARITH_TAC];
      SUBGOAL_THEN
       `norm(SND (y:(I->real)#(I->complex)) w) <= Sy /\
        norm(Cx s * SND (e:(I->real)#(I->complex)) w) <= Se /\
        SND y w = SND (x:(I->real)#(I->complex)) w +
                  Cx s * SND e w`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `SND (x:(I->real)#(I->complex)) w =
        SND (y:(I->real)#(I->complex)) w +
        --(Cx s * SND (e:(I->real)#(I->complex)) w)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC NORM_TRIANGLE_LE THEN REWRITE_TAC[NORM_NEG] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[]]) in

  let REAL_POW_DECAY_TRANSFER = prove
   (`!a:real y e N C n.
       &1 <= a /\ &0 <= y /\ &0 <= e /\ &0 <= N /\ a <= y * e /\
       y pow n * N <= C
       ==> N <= (C * e pow n) * inv(a pow n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (a:real) pow n` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `N * (y * e:real) pow n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `N * (y * e) = (y * N) * e:real`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE]]) in

  let MIXED_PATH_LIPSCHITZ =
    let SUPF0_TAC y =
      MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> &0 <= &1 + s`) THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; y] ADH_L198_SUPF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1) in
    prove
   (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                    (I->real)#(I->complex)->complex) e x n C t.
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           /\
                x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION ((cpl:I->bool))
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       (!y. y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
            ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                          {norm(SND y w) | w IN (cpl:I->bool)}))
                pow n * norm(d [e] y) <= C) /\
       dist(t,vec 0) < &1
       ==> norm(d [] (RESTRICTION ((rpl:I->bool))
                        (\v. FST x v + drop t * FST e v),
                      RESTRICTION ((cpl:I->bool))
                        (\v. SND x v + Cx(drop t) * SND e v)) -
                d [] (RESTRICTION ((rpl:I->bool))
                        (\v. FST x v + drop(vec 0) * FST e v),
                      RESTRICTION ((cpl:I->bool))
                        (\v. SND x v + Cx(drop(vec 0)) * SND e v))) <=
           ((C * (&1 + sup({abs(FST e v) | v IN (rpl:I->bool)} UNION
                            {norm(SND e w) | w IN (cpl:I->bool)}))
                 pow n) *
            inv((&1 + sup({abs(FST x v) | v IN (rpl:I->bool)} UNION
                          {norm(SND x w) | w IN (cpl:I->bool)}))
                pow n)) * norm(t - vec 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. (d:((I->real)#(I->complex))list->
                    (I->real)#(I->complex)->complex) []
         (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop t * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))`;
      `\t:real^1. (d:((I->real)#(I->complex))list->
                    (I->real)#(I->complex)->complex) [e]
         (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop t * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))`;
      `ball(vec 0:real^1,&1)`;
      `((C:real) *
        (&1 + sup({abs(FST (e:(I->real)#(I->complex)) v) |
                   v IN (rpl:I->bool)} UNION
                  {norm(SND e w) | w IN (cpl:I->bool)})) pow n) *
       inv((&1 + sup({abs(FST (x:(I->real)#(I->complex)) v) |
                      v IN (rpl:I->bool)} UNION
                     {norm(SND x w) | w IN (cpl:I->bool)}))
           pow (n:num))`] VECTOR_DERIVATIVE_CONVEX_BOUND) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[CONVEX_BALL] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`rpl:I->bool`; `cpl:I->bool`;
          `d:((I->real)#(I->complex))list->
             (I->real)#(I->complex)->complex`;
          `[]:((I->real)#(I->complex))list`;
          `e:(I->real)#(I->complex)`;
          `x:(I->real)#(I->complex)`; `u:real^1`]
         MIXED_PATH_HAS_VECTOR_DERIVATIVE) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `u:real^1` THEN REWRITE_TAC[IN_BALL_0; NORM_1] THEN
        DISCH_TAC THEN MATCH_MP_TAC REAL_POW_DECAY_TRANSFER THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `(RESTRICTION
            ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop u * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop u) * SND e v))`] ADH_L198_SUPF) THEN
              ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th ->
          EXISTS_TAC (mk_comb(`(+) (&1:real)`, rand(concl(CONJUNCT1 th)))) THEN
          ASSUME_TAC(CONJUNCT1 th)) THEN
        REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> &1 <= &1 + s`) THEN
          MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
              `x:(I->real)#(I->complex)`]
                 ADH_L198_SUPF) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
          ASM_SIMP_TAC[REAL_ARITH `(&0:real) <= s ==> &0 <= &1 + s`];
          SUPF0_TAC `e:(I->real)#(I->complex)`;
          MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
              `x:(I->real)#(I->complex)`;
                         `(RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop u * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop u) * SND e v))`;
              `e:(I->real)#(I->complex)`;
                         `drop u`] MIXED_PATH_SUP_LE) THEN
          REWRITE_TAC[] THEN ANTS_TAC THENL
           [ASM_SIMP_TAC[REAL_LT_IMP_LE; RESTRICTION];
            DISCH_THEN(fun th -> MATCH_ACCEPT_TAC th)];
          FIRST_X_ASSUM(MP_TAC o SPEC `(RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v +
                 drop u * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop u) * SND e v))`) THEN REWRITE_TAC[] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                      cartesian_product; IN_ELIM_THM; IN_UNIV;
                      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]]];
      DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `t:real^1`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_BALL; DIST_REFL; REAL_LT_01] THEN
        ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]]]) in

  let LEFT_INVARIANT_MEASURE_INTEGRAL = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(group_mul G a x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\x. (h:A->real^N) x$i`]
             LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in

  let MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO = prove
   (`!(rpl:I->bool) (cpl:I->bool) mu g d e.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
                  (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
     d [] = g /\
     (!l e x.
        e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
        x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                         (\v. FST x v + drop t * FST e v),
                       RESTRICTION ((cpl:I->bool))
                         (\v. SND x v + Cx(drop t) * SND e v)))
             has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (d l)) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> measure_integral mu (d [e]) = Cx(&0)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ABBREV_TAC `n0 = CARD((rpl:I->bool)) +
                     2 * CARD((cpl:I->bool)) + 1` THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [e]`;
          `n0:num`] AP_MIXED_SUP_DECAY) THEN
    ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    SUBGOAL_THEN `measure_carrier
      (mu:((I->real)#(I->complex))measure_space) =
        ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
                  left_invariant_measure (ring_additive_group(mixed_shape_ring
                      (rpl:I->bool) (cpl:I->bool))) mu`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring
         (rpl:I->bool) (cpl:I->bool)))
                    (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
                      (mu:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure;
        TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(mu:((I->real)#(I->complex))measure_space)`;
        `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`]
           MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `(mu:((I->real)#(I->complex))measure_space)`;
        `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [e]`]
           MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:real^1. measure_integrable
       (mu:((I->real)#(I->complex))measure_space) (\x.
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
             (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v + drop
              (t:real^1) * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))) /\
                 measure_integral mu (\x. d [] (RESTRICTION
                   ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v + drop
              (t:real^1) * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))) =
                 measure_integral mu (d [])`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      SUBGOAL_THEN `(RESTRICTION ((rpl:I->bool))
            (\v. drop (t:real^1) * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. Cx(drop t) * SND e v)) IN ring_carrier(mixed_shape_ring
                (rpl:I->bool) (cpl:I->bool))`
      ASSUME_TAC THENL
       [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                    cartesian_product; IN_ELIM_THM; IN_UNIV;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_additive_group(mixed_shape_ring (rpl:I->bool)
          (cpl:I->bool))`;
        `(mu:((I->real)#(I->complex))measure_space)`;
                     `(RESTRICTION ((rpl:I->bool))
            (\v. drop (t:real^1) * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. Cx(drop t) * SND e v))`;
              `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                  complex) []`]
                  LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
        [`(mu:((I->real)#(I->complex))measure_space)`; `\x.
          (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
              (RESTRICTION
              ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v + drop
              (t:real^1) * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))`;
                     `\x.
                       (d:((I->real)#(I->complex))list->(I->real)#(I->
                           complex)->complex) []
                           (group_mul
                        (ring_additive_group(mixed_shape_ring (rpl:I->bool)
                            (cpl:I->bool)))
                        (RESTRICTION ((rpl:I->bool))
            (\v. drop (t:real^1) * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. Cx(drop t) * SND e v)) x)`] MEASURE_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN X_GEN_TAC
         `y:(I->real)#(I->complex)` THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`;
          `e:(I->real)#(I->complex)`; `t:real^1`]
               MIXED_PATH_RING_ADD) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(mu:((I->real)#(I->complex))measure_space)`;
       `\(t:real^1) (x:(I->real)#(I->complex)).
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
             (RESTRICTION ((rpl:I->bool))
            (\v. FST (x:(I->real)#(I->complex)) v + drop
              (t:real^1) * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v))`;
              `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                  complex) [e]`;
      `\x:(I->real)#(I->complex). ((C:real) * (&1 +
        sup({abs(FST (e:(I->real)#(I->complex)) v) | v IN
          (rpl:I->bool)} UNION
              {norm(SND e w) | w IN (cpl:I->bool)})) pow n0) *
                   inv((&1 + sup({abs(FST
                     (x:(I->real)#(I->complex)) v) | v IN
                       (rpl:I->bool)} UNION
              {norm(SND x w) | w IN (cpl:I->bool)})) pow n0)`;
      `vec 0:real^1`; `&1:real`] HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MIXED_SUP_POW_INV_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "n0" THEN ARITH_TAC;
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC MIXED_PATH_LIPSCHITZ THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`[]:((I->real)#(I->complex))list`;
           `e:(I->real)#(I->complex)`;
             `x:(I->real)#(I->complex)`]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    EXISTS_TAC `\t:real^1. measure_integral
      (mu:((I->real)#(I->complex))measure_space)
        ((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [])`
            THEN
    EXISTS_TAC `vec 0:real^1` THEN
    ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST]) in

  let COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT = prove
   (`!(c:complex) (f:real^1->complex) f' x.
       (f has_vector_derivative f') (at x)
       ==> ((\t. c * f t) has_vector_derivative c * f') (at x)`,
    (* Multivariate/canal.ml *)
    MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) in

  let MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE = prove
   (`!(A:(B)list->((B)list->C->complex)->C->complex) (c:B->complex)
     (p:real^1->C) x.
       (!d. A [] d = d []) /\
       (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
       ==> !l d d'. (!m. ((\t. d m (p t)) has_vector_derivative d' m x) (at
         (vec 0)))
                    ==> ((\t. A l d (p t)) has_vector_derivative A l d' x) (at
                      (vec 0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) in

  let MIXED_ACHAIN_DECAY = prove
   (`!(A:(B)list->((B)list->C->complex)->C->complex) (c:B->complex) (s:C->bool)
     (q:C->real).
       (!d. A [] d = d []) /\
       (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
         /\
       (!x. x IN s ==> &0 <= q x)
       ==> !l d. (!m. ?b. !x. x IN s ==> q x * norm(d m x) <= b)
                 ==> ?b. !x. x IN s ==> q x * norm(A l d x) <= b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC list_INDUCT THEN
      CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `e:B` THEN X_GEN_TAC `l:(B)list` THEN DISCH_TAC THEN
    X_GEN_TAC `d:(B)list->C->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun ih ->
      MP_TAC(SPEC `d:(B)list->C->complex` ih) THEN
      MP_TAC(SPEC `\m. (d:(B)list->C->complex) (CONS e m)` ih)) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN DISCH_THEN(X_CHOOSE_TAC
      `b1:real`) THEN
    EXISTS_TAC `norm((c:B->complex) e) * b1 + b2` THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (q:C->real) x` ASSUME_TAC THENL [ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((c:B->complex) e) *
                ((q:C->real) x *
                 norm((A:(B)list->((B)list->C->complex)->C->complex) l d x)) +
                q x * norm(A l (\m. (d:(B)list->C->complex) (CONS e m)) x)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_RING `n * (q * a) + q * b = q * (n * a + b:real)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_TRIANGLE];
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[REAL_LE_LMUL;
        NORM_POS_LE]]) in

  let CEXP_AFFINE_HAS_VECTOR_DERIVATIVE = prove
   (`!a r. ((\t. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))))
     has_vector_derivative
            cexp(--(Cx(&2 * pi) * ii * Cx a)) * --(Cx(&2 * pi) * ii * Cx r))
              (at (vec 0))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))) =
      (\t. (\z. cexp(--(Cx(&2 * pi) * ii * (Cx a + z * Cx r)))) (Cx(drop t)))`
     SUBST1_TAC THENL [REWRITE_TAC[CX_ADD; CX_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN
    REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    CONV_TAC COMPLEX_RING) in

  let MIXED_ACHAIN_SCHWARTZ_DECAY = prove
   (`!(ch:((I->real)#(I->complex))list->
         (((I->real)#(I->complex))list->
          (I->real)#(I->complex)->complex)->
         (I->real)#(I->complex)->complex) c (rpl:I->bool) (cpl:I->bool).
       (!d. ch [] d = d []) /\
       (!e l d. ch (CONS e l) d = \z. c e * ch l d z + ch l (\m. d (CONS e m))
         z)
       ==> !d. (!l n v. ?b. !x.
                 x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                 ==> (v IN (rpl:I->bool)
                      ==> abs(FST x v) pow n * norm(d l x) <= b) /\
                     (v IN (cpl:I->bool)
                      ==> norm(SND x v) pow n * norm(d l x) <= b))
               ==> (!l n v. ?b. !x.
                 x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                 ==> (v IN (rpl:I->bool)
                      ==> abs(FST x v) pow n * norm(ch l d x) <= b) /\
                     (v IN (cpl:I->bool)
                      ==> norm(SND x v) pow n * norm(ch l d x) <= b))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `l:((I->real)#(I->complex))list` THEN X_GEN_TAC
      `n:num` THEN X_GEN_TAC `v:I` THEN
    SUBGOAL_THEN `?b1. !x:(I->real)#(I->complex). x IN
      ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((v:I) IN (rpl:I->bool) ==> abs(FST x v) pow n *
          norm((ch:((I->real)#(I->complex))list->(((I->real)#(I->
              complex))list->(I->real)#(I->complex)->complex)->(I->real)#(I->
                  complex)->
                complex) (l:((I->real)#(I->complex))list)
                  (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                      complex) x) <= b1)`
     (X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1")) THENL
     [ASM_CASES_TAC `(v:I) IN (rpl:I->bool)` THEN
       ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
        [`ch:(((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->complex)->(I->real)#(I->complex)->
              complex)`;
        `c:(I->real)#(I->complex)->complex`;
          `ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`;
        `\x:(I->real)#(I->complex). abs(FST x v) pow n`]
          MIXED_ACHAIN_DECAY)) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC
        `m:((I->real)#(I->complex))list` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`m:((I->real)#(I->complex))list`; `n:num`;
          `v:I`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b2. !x:(I->real)#(I->complex). x IN
      ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((v:I) IN (cpl:I->bool) ==> norm(SND x v) pow n *
          norm((ch:((I->real)#(I->complex))list->(((I->real)#(I->
              complex))list->(I->real)#(I->complex)->complex)->(I->real)#(I->
                  complex)->
                complex) (l:((I->real)#(I->complex))list)
                  (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                      complex) x) <= b2)`
     (X_CHOOSE_THEN `b2:real` (LABEL_TAC "b2")) THENL
     [ASM_CASES_TAC `(v:I) IN (cpl:I->bool)` THEN
       ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
        [`ch:(((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->complex)->(I->real)#(I->complex)->
              complex)`;
        `c:(I->real)#(I->complex)->complex`;
          `ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`;
        `\x:(I->real)#(I->complex). norm(SND x v) pow n`]
          MIXED_ACHAIN_DECAY)) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC
        `m:((I->real)#(I->complex))list` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`m:((I->real)#(I->complex))list`; `n:num`;
          `v:I`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `max (b1:real) b2` THEN X_GEN_TAC
      `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    REMOVE_THEN "b1" (MP_TAC o SPEC
      `x:(I->real)#(I->complex)`) THEN
    REMOVE_THEN "b2" (MP_TAC o SPEC
      `x:(I->real)#(I->complex)`) THEN
    ASM_REWRITE_TAC[REAL_LE_MAX] THEN MESON_TAC[]) in

  let NORM_CEXP_TRACE_CHAR = prove
   (`!r. norm(cexp(--(Cx(&2 * pi) * ii * Cx r))) = &1`,
    REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                REAL_MUL_RZERO; REAL_EXP_0]) in

  let MIXED_SCHWARTZ_WEIGHT_TOWER = prove
   (`!(rpl:I->bool) (cpl:I->bool) (w:(I->real)#(I->complex)->complex)
     (c:(I->real)#(I->complex)->complex)
       (g:(I->real)#(I->complex)->complex)
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex).
     (!x e. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
         x IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. w (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v))) has_vector_derivative w x * c e) (at (vec 0))) /\
     (!x. norm(w x) = &1) /\ d [] = g /\
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\ x IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v)))
             has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool))
        ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
          <= b) /\
            (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
              x) <= b))
     ==> ?dh. dh [] = (\x. w x * g x) /\
          (!e. dh [e] = (\x. w x * (c e * g x + d [e] x))) /\
          (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool)
              (cpl:I->bool)) /\ x IN
            ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. dh l (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v)))
             has_vector_derivative dh (CONS e l) x) (at (vec 0))) /\
          (!l. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (dh l))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(prove_recursive_functions_exist list_RECURSION
     `(!d.
       (ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
           real)#(I->complex)->
           complex)->(I->real)#(I->complex)->complex) [] d = d
             []) /\
      (!e l d. ch (CONS e l) d = \z.
        (c:(I->real)#(I->complex)->complex) e * ch l d z + ch l
          (\m. d (CONS e m)) z)`) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->
          complex)->(I->real)#(I->complex)->complex`
            STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\ x IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. (w:(I->real)#(I->complex)->complex)
          (RESTRICTION ((rpl:I->bool)) (\v. FST
            (x:(I->real)#(I->complex)) v + drop t * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v)) *
              (ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex)->(I->real)#(I->complex)->
                    complex) l
                      (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                          complex)
                          (RESTRICTION ((rpl:I->bool)) (\v.
                            FST (x:(I->real)#(I->complex)) v +
                              drop t * FST
                                (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v))) has_vector_derivative
             (w:(I->real)#(I->complex)->complex) x * ch (CONS e
               l) d x) (at (vec 0))`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
       `e:(I->real)#(I->complex)`;
         `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\t:real^1.
        (w:(I->real)#(I->complex)->complex) (RESTRICTION
          ((rpl:I->bool)) (\v. FST
            (x:(I->real)#(I->complex)) v + drop t * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v))`;
        `\t:real^1.
          (ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
              real)#(I->complex)->complex)->(I->real)#(I->complex)->
                complex) l
                  (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                      complex) (RESTRICTION
                      ((rpl:I->bool)) (\v. FST
                        (x:(I->real)#(I->complex)) v + drop t *
                          FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v))`; `(w:(I->real)#(I->complex)->complex) x
              * (c:(I->real)#(I->complex)->complex) e`;
        `(ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->
            complex)->(I->real)#(I->complex)->complex) l (\m.
              (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                  (CONS e m)) x`; `vec
                  0:real^1`]
        HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MP_TAC(BETA_RULE(ISPECL
            [`ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->
                (I->real)#(I->complex)->complex)->(I->real)#(I->complex)->
                  complex`; `\e:(I->real)#(I->complex).
                    (c:(I->real)#(I->complex)->complex) e`;
                      `\t:real^1. (RESTRICTION ((rpl:I->bool)) (\v. FST
                          (x:(I->real)#(I->complex)) v + drop t
                            * FST (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v))`; `x:(I->real)#(I->complex)`]
            MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MIXED_PATH_AT_0] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->
          complex)->(I->real)#(I->complex)->complex`;
            `\e:(I->real)#(I->complex).
              (c:(I->real)#(I->complex)->complex) e`; `rpl:I->bool`;
                  `cpl:I->bool`] MIXED_ACHAIN_SCHWARTZ_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dec") THEN
    EXISTS_TAC `\l x:(I->real)#(I->complex).
      (w:(I->real)#(I->complex)->complex) x *
        (ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->
            complex)->(I->real)#(I->complex)->complex) l
              (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                  x` THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l0:((I->real)#(I->complex))list` THEN
      REWRITE_TAC[mixed_shape_schwartz] THEN
    EXISTS_TAC `\l x:(I->real)#(I->complex).
      (w:(I->real)#(I->complex)->complex) x *
        (ch:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->
            complex)->(I->real)#(I->complex)->complex) (APPEND
              l l0)
                (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                    complex) x` THEN
    REWRITE_TAC[APPEND] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
       `e:(I->real)#(I->complex)`;
         `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
    MAP_EVERY X_GEN_TAC [`m:((I->real)#(I->complex))list`;
      `n:num`; `v:I`] THEN
    USE_THEN "dec" (MP_TAC o SPECL [`APPEND
      (m:((I->real)#(I->complex))list) l0`; `n:num`;
        `v:I`]) THEN
    REWRITE_TAC[]) in

  let MIXED_FOURIER_TOWER_DUAL = prove
   (`!(rpl:I->bool) (cpl:I->bool) mu (g:(I->real)#(I->complex)->complex)
     (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
         (e:(I->real)#(I->complex))
         (y:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
     d [] = g /\
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\ x IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v)))
             has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool))
        ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
          <= b) /\
            (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
              x) <= b)) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST
         (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * d [e] x) =
         Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST e
           v * FST (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v))) * measure_integral
             mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST
                 x v * FST
                 (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * g x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v)))))`;
             `\e:(I->real)#(I->complex). --(Cx(&2 * pi) * ii *
               Cx(sum ((rpl:I->bool)) (\v. FST e v * FST
                 (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v))))`;
      `g:(I->real)#(I->complex)->complex`;
        `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`]
            MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NORM_CEXP_TRACE_CHAR] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[] MIXED_TRACE_PATH;
        CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex` (fun
          th ->
      MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))) THEN
    SUBGOAL_THEN `!l. measure_integrable mu
      ((dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l)`
          ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
       `mu:((I->real)#(I->complex))measure_space`;
         `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l`]
        MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`;
            `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
                `e:(I->real)#(I->complex)`]
      MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(fun h1 -> DISCH_THEN(fun h0 ->
      SUBGOAL_THEN `(\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
        ((rpl:I->bool)) (\v. FST x v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) *
             (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                 [e] x) =
                    (\x.
                      (dh:((I->real)#(I->complex))list->(I->real)#(I->
                          complex)->complex) [e] x -
                          --(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST
                              e v * FST
                              (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v)))) * dh [] x) /\
                    (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
                      ((rpl:I->bool)) (\v. FST x v * FST
                        (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) *
             (g:(I->real)#(I->complex)->complex) x) = dh []`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[h0; SPEC `e:(I->real)#(I->complex)` h1;
         FUN_EQ_THM] THEN GEN_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC])) THEN
    MP_TAC(BETA_RULE(ISPECL
      [`mu:((I->real)#(I->complex))measure_space`;
        `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
            [e]`;
      `\x:(I->real)#(I->complex). --(Cx(&2 * pi) * ii * Cx(sum
        ((rpl:I->bool)) (\v. FST e v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v)))) *
             (dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                 [] x`]
                 MEASURE_INTEGRAL_SUB)) THEN
    MP_TAC(ISPECL [`mu:((I->real)#(I->complex))measure_space`;
      `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`;
          `--(Cx(&2 * pi) * ii * Cx(sum
          ((rpl:I->bool)) (\v. FST e v * FST
            (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v))))`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in

  let MIXED_FOURIER_TOWER_DUAL_POW = prove
   (`!(rpl:I->bool) (cpl:I->bool) mu (g:(I->real)#(I->complex)->complex)
     (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
         (e:(I->real)#(I->complex))
         (y:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
     d [] = g /\
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\ x IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
            SND e v)))
             has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool))
        ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
          <= b) /\
            (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
              x) <= b)) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> !m. measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST
         (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * d (REPLICATE m
             e) x) =
         (Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST
           e v * FST (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v)))) pow m *
             measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
               ((rpl:I->bool)) (\v. FST x v * FST
                 (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * g x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[REPLICATE; complex_pow; COMPLEX_MUL_LID] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
      `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
          (REPLICATE m e)`; `\l.
          (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
              (APPEND l (REPLICATE m e))`;
      `e:(I->real)#(I->complex)`;
        `y:(I->real)#(I->complex)`]
          MIXED_FOURIER_TOWER_DUAL) THEN
    REWRITE_TAC[APPEND] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in

  (* Local copies of the local lemmas l112_* of                              *)
  (* FLT/measureusums.ml, renamed au3_*.                                     *)
  let au3_real_integral_abs_le = prove
     (`!m (f:A->real).
            measure_real_integrable m f
            ==> measure_real_integrable m (\x. abs(f x)) /\
                abs(measure_real_integral m f) <=
                measure_real_integral m (\x. abs(f x))`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `measure_real_integrable (m:A measure_space)
                      (\x. abs((f:A->real) x))` ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
        MEASURE_REAL_INTEGRAL_NEG) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= c /\ --a <= c ==> abs a <= c`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE;
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REWRITE_TAC[] THEN REAL_ARITH_TAC) in

  let au3_integrable_imp_measurable = prove
     (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
      REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]) in

  let au3_integrable_norm = prove
     (`!m (f:A->real^N).
            measure_integrable m f
            ==> measure_real_integrable m (\x. norm(f x))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
        `\x. sum (1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[au3_integrable_imp_measurable; CONTINUOUS_AT_LIFT_NORM];
        MP_TAC(ISPECL [`m:A measure_space`;
          `\i x. abs((f:A->real^N) x$i)`; `1..dimindex(:N)`]
          MEASURE_REAL_INTEGRAL_SUM) THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
         [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->real^N) x$i`]
            au3_real_integral_abs_le) THEN
          REWRITE_TAC[] THEN ANTS_TAC THENL
           [ASM_MESON_TAC[measure_integrable]; SIMP_TAC[]];
          SIMP_TAC[ETA_AX]];
        REWRITE_TAC[NORM_POS_LE; NORM_LE_L1]]) in

  let au3_integral_norm_le = prove
     (`!m (f:A->real^N).
            measure_integrable m f
            ==> norm(measure_integral m f) <=
                measure_real_integral m (\x. norm(f x))`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP au3_integrable_norm) THEN
      ABBREV_TAC `v:real^N = measure_integral m (f:A->real^N)` THEN
      SUBGOAL_THEN
       `!i. 1 <= i /\ i <= dimindex(:N)
            ==> measure_real_integrable m (\x. (f:A->real^N) x$i) /\
                (v:real^N)$i = measure_real_integral m (\x. f x$i)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN
        ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!i. 1 <= i /\ i <= dimindex(:N)
            ==> measure_real_integrable m
                  (\x. (v:real^N)$i * (f:A->real^N) x$i) /\
                measure_real_integral m (\x. v$i * f x$i) = v$i * v$i`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->real^N) x$i`;
          `(v:real^N)$i`] MEASURE_REAL_INTEGRAL_LMUL) THEN
        REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable m (\x. (v:real^N) dot (f:A->real^N) x) /\
        v dot v = measure_real_integral m (\x. v dot f x)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[dot] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\i x. (v:real^N)$i * (f:A->real^N) x$i`; `1..dimindex(:N)`]
          MEASURE_REAL_INTEGRAL_SUM) THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
        MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= measure_real_integral m (\x. norm((f:A->real^N) x))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
        ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `norm(v:real^N) * norm v <=
        norm v * measure_real_integral m (\x. norm((f:A->real^N) x))`
      MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_2; NORM_POW_2] THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
          `norm(v:real^N)`] MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[NORM_CAUCHY_SCHWARZ];
        ALL_TAC] THEN
      DISCH_TAC THEN ASM_CASES_TAC `norm(v:real^N) = &0` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < norm(v:real^N)` ASSUME_TAC THENL
       [ASM_SMT_TAC[NORM_POS_LE; REAL_LT_LE]; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_LMUL_EQ]) in

  let MIXED_SCHWARTZ_CHAR_MUL = prove
   (`!(rpl:I->bool) (cpl:I->bool) (g:(I->real)#(I->complex)->complex)
     (y:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
         (rpl:I->bool) (cpl:I->bool) g
     ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. cexp(--(Cx(&2 *
         pi) * ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST
         (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * g x)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC o
          REWRITE_RULE[mixed_shape_schwartz]) THEN
    MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v)))))`;
             `\e:(I->real)#(I->complex). --(Cx(&2 * pi) * ii *
               Cx(sum ((rpl:I->bool)) (\v. FST e v * FST
                 (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v))))`;
      `g:(I->real)#(I->complex)->complex`;
        `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`]
            MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NORM_CEXP_TRACE_CHAR] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[] MIXED_TRACE_PATH;
        CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `[]:((I->real)#(I->complex))list`) THEN
        ASM_REWRITE_TAC[]) in

  let CEXP_AFFINE_LIPSCHITZ = prove
   (`!a r (t:real^1).
       norm(cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) -
            cexp(--(Cx(&2 * pi) * ii * Cx a))) <= &2 * pi * abs r * norm t`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))`;
      `\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) *
                  --(Cx(&2 * pi) * ii * Cx r)`;
      `(:real^1)`; `&2 * pi * abs r`] VECTOR_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `s:real^1` THEN
        SUBGOAL_THEN
         `(\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))) =
          (\t. (\z. cexp(--(Cx(&2 * pi) * ii * (Cx a + z * Cx r)))) (Cx(drop
            t)))`
         SUBST1_TAC THENL [REWRITE_TAC[CX_ADD; CX_MUL]; ALL_TAC] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
        COMPLEX_DIFF_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
        CONV_TAC COMPLEX_RING;
        GEN_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_TRACE_CHAR; NORM_NEG;
                    COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
        MP_TAC PI_POS THEN SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM;
          REAL_ARITH `(&0:real) < x ==> abs x = x`] THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_ASSOC; REAL_LE_REFL]];
      DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
      REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID; VECTOR_SUB_RZERO;
                  GSYM REAL_MUL_ASSOC]]) in

  let MIXED_SCHWARTZ_CMUL = prove
   (`!(rpl:I->bool) (cpl:I->bool) (c:complex)
     (g:(I->real)#(I->complex)->complex).
     mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g ==>
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. c * g x)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\(l:((I->real)#(I->complex))list)
      (x:(I->real)#(I->complex)). c *
        (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l x`
            THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT
       THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
        `n:num`; `v:I`] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL
        [`l:((I->real)#(I->complex))list`; `n:num`;
          `v:I`]) THEN
      EXISTS_TAC `norm(c:complex) * b` THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * c * d = c *
        a * d`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]) in

  let MIXED_SCHWARTZ_TRACE_CMUL = prove
   (`!(rpl:I->bool) (cpl:I->bool) (g:(I->real)#(I->complex)->complex)
     (e:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
         (rpl:I->bool) (cpl:I->bool) g /\ e IN ring_carrier(mixed_shape_ring
             (rpl:I->bool) (cpl:I->bool))
     ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. --(Cx(&2 * pi) *
         ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST e v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v)))) * g
           x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `g:(I->real)#(I->complex)->complex`;
        `e:(I->real)#(I->complex)`]
          MIXED_SCHWARTZ_LINEAR_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ISPECL [`rpl:I->bool`; `cpl:I->bool`;
        `--(Cx(&2 * pi) * ii)`]
      MIXED_SCHWARTZ_CMUL)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      GEN_TAC THEN
    CONV_TAC COMPLEX_RING) in

  let MIXED_FOURIER_HAS_VECTOR_DERIVATIVE = prove
   (`!(rpl:I->bool) (cpl:I->bool) (mu:((I->real)#(I->complex))measure_space)
     (g:(I->real)#(I->complex)->complex)
       (y:(I->real)#(I->complex))
         (e:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g /\ e IN
         ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> ((\t. measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
         ((rpl:I->bool)) (\v. FST
           (y:(I->real)#(I->complex)) v + drop t * FST
             (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (RESTRICTION ((rpl:I->bool)) (\v. FST
             (y:(I->real)#(I->complex)) v + drop t * FST
               (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v))))) * g x)) has_vector_derivative
          measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
            ((rpl:I->bool)) (\v. FST x v * FST
              (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * (--(Cx(&2 * pi)
             * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
               (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (e:(I->real)#(I->complex)) v)))) * g x))) (at (vec
             0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!(x:(I->real)#(I->complex)) (t:real^1). (sum
      ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v * FST (RESTRICTION
          ((rpl:I->bool)) (\v. FST
            (y:(I->real)#(I->complex)) v + drop t * FST
              (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND (RESTRICTION
             ((rpl:I->bool)) (\v. FST
               (y:(I->real)#(I->complex)) v + drop t * FST
                 (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v))) = (sum ((rpl:I->bool)) (\v. FST
              (x:(I->real)#(I->complex)) v * FST
                (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (y:(I->real)#(I->complex)) v))) + drop t * (sum
               ((rpl:I->bool)) (\v. FST
                 (x:(I->real)#(I->complex)) v * FST
                   (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (e:(I->real)#(I->complex)) v)))`
     (ASSUME_TAC o REWRITE_RULE[]) THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`;
        `e:(I->real)#(I->complex)`;
          `x:(I->real)#(I->complex)`; `t:real^1`]
            MIXED_TRACE_PATH) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_SYM; COMPLEX_MUL_SYM] THEN
        SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:(I->real)#(I->complex))
      (h:(I->real)#(I->complex)->complex). mixed_shape_schwartz (rpl:I->bool)
          (cpl:I->bool) h
        ==> measure_integrable mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
          ((rpl:I->bool)) (\v. FST x v * FST
            (z:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (z:(I->real)#(I->complex)) v))))) * h x)`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
        `mu:((I->real)#(I->complex))measure_space`;
          `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii
            * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
              (z:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (z:(I->real)#(I->complex)) v))))) *
             (h:(I->real)#(I->complex)->complex) x`]
        MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
      ASM_SIMP_TAC[MIXED_SCHWARTZ_CHAR_MUL];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`mu:((I->real)#(I->complex))measure_space`; `\(t:real^1)
        (x:(I->real)#(I->complex)). cexp(--(Cx(&2 * pi) * ii *
          Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
            (RESTRICTION ((rpl:I->bool)) (\v. FST
              (y:(I->real)#(I->complex)) v + drop t * FST
                (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (RESTRICTION ((rpl:I->bool)) (\v. FST
             (y:(I->real)#(I->complex)) v + drop t * FST
               (e:(I->real)#(I->complex)) v),
          RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
            SND e v)) v))))) *
              (g:(I->real)#(I->complex)->complex) x`;
      `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * (--(Cx(&2 * pi)
             * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
               (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (e:(I->real)#(I->complex)) v)))) *
             (g:(I->real)#(I->complex)->complex) x)`;
      `\x:(I->real)#(I->complex). (&2 * pi) * norm(Cx(sum
        ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v * FST
            (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (e:(I->real)#(I->complex)) v))) *
               (g:(I->real)#(I->complex)->complex) x)`; `vec
                 0:real^1`; `&1:real`]
      HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL)) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MIXED_SCHWARTZ_TRACE_CMUL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`mu:((I->real)#(I->complex))measure_space`;
         `\x:(I->real)#(I->complex). norm(Cx(sum
           ((rpl:I->bool)) (\v. FST
             (x:(I->real)#(I->complex)) v * FST
               (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (e:(I->real)#(I->complex)) v))) *
               (g:(I->real)#(I->complex)->complex) x)`; `&2 *
                 pi`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC au3_integrable_norm THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
        `mu:((I->real)#(I->complex))measure_space`;
          `\x:(I->real)#(I->complex). Cx(sum
            ((rpl:I->bool)) (\v. FST
              (x:(I->real)#(I->complex)) v * FST
                (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (e:(I->real)#(I->complex)) v))) *
               (g:(I->real)#(I->complex)->complex) x`]
        MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
      ASM_SIMP_TAC[MIXED_SCHWARTZ_LINEAR_MUL];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC
      `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO;
      REAL_ADD_RID] THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
        VECTOR_SUB_RZERO] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(((a:real) * b) * (c * d)) * e = (a * b * c
        * e) * d`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE;
        CEXP_AFFINE_LIPSCHITZ];
      MP_TAC(ISPECL [`(sum ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (y:(I->real)#(I->complex)) v)))`; `(sum
               ((rpl:I->bool)) (\v. FST
                 (x:(I->real)#(I->complex)) v * FST
                   (e:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND
           (x:(I->real)#(I->complex)) v * SND
             (e:(I->real)#(I->complex)) v)))`]
               CEXP_AFFINE_HAS_VECTOR_DERIVATIVE) THEN
      DISCH_THEN(MP_TAC o BETA_RULE o SPEC
        `(g:(I->real)#(I->complex)->complex) x` o
        MATCH_MP (ONCE_REWRITE_RULE[COMPLEX_MUL_SYM]
          COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT)) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC
        COMPLEX_RING]) in

  let MIXED_FOURIER_NORM_BOUND = prove
   (`!(rpl:I->bool) (cpl:I->bool) (mu:((I->real)#(I->complex))measure_space)
     (f:(I->real)#(I->complex)->complex)
       (y:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) f
     ==> norm(measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
       ((rpl:I->bool)) (\v. FST x v * FST
         (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * f x)) <=
             measure_real_integral mu (\x. norm(f x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
          (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) *
             (f:(I->real)#(I->complex)->complex) x`]
               au3_integral_norm_le) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_TRACE_CHAR; REAL_MUL_LID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
          Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
            (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) *
             (f:(I->real)#(I->complex)->complex) x`]
      MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    ASM_SIMP_TAC[MIXED_SCHWARTZ_CHAR_MUL]) in

  let MIXED_FOURIER_TRACE_POW_DECAY = prove
   (`!(rpl:I->bool) (cpl:I->bool) (mu:((I->real)#(I->complex))measure_space)
     (h:(I->real)#(I->complex)->complex)
       (e:(I->real)#(I->complex)) n.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) h /\ e IN
         ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> ?b. !y. abs(sum ((rpl:I->bool)) (\v. FST e v * FST
       (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
           (y:(I->real)#(I->complex)) v))) pow n *
             norm(measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
               ((rpl:I->bool)) (\v. FST x v * FST
                 (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * h x)) <= b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
      (h:(I->real)#(I->complex)->complex)`) THEN
        REWRITE_TAC[mixed_shape_schwartz] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
      ((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
          (REPLICATE n
          (e:(I->real)#(I->complex))))` ASSUME_TAC THENL
     [REWRITE_TAC[mixed_shape_schwartz] THEN EXISTS_TAC
       `\m:((I->real)#(I->complex))list.
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
             (APPEND m (REPLICATE n
             (e:(I->real)#(I->complex))))` THEN
      ASM_REWRITE_TAC[APPEND] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `measure_real_integral mu (\x.
      norm((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
          (REPLICATE n
          (e:(I->real)#(I->complex))) x)) / (&2 * pi) pow
            n` THEN
    X_GEN_TAC `y:(I->real)#(I->complex)` THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `h:(I->real)#(I->complex)->complex`;
          `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
              `e:(I->real)#(I->complex)`;
                `y:(I->real)#(I->complex)`]
      MIXED_FOURIER_TOWER_DUAL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
            (REPLICATE n
            (e:(I->real)#(I->complex)))`;
              `y:(I->real)#(I->complex)`]
      MIXED_FOURIER_NORM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
      COMPLEX_NORM_II;
                REAL_ABS_MUL; REAL_ABS_NUM; REAL_MUL_LID; REAL_MUL_RID] THEN
    MP_TAC PI_POS THEN
    SIMP_TAC[REAL_ARITH `(&0:real) < x ==> abs x = x`; REAL_LE_RDIV_EQ;
      REAL_POW_LT; REAL_LT_MUL;
             REAL_OF_NUM_LT; ARITH] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC) in

  let au3_mixed_restriction_in = prove
   (`!(rpl:I->bool) (cpl:I->bool) (f1:I->real) (f2:I->complex).
       (RESTRICTION ((rpl:I->bool)) f1,RESTRICTION
         ((cpl:I->bool)) f2) IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`,
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                cartesian_product; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                  IN_UNIV] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]) in

  let MIXED_FOURIER_SCHWARTZ_DECAY = prove
   (`!(rpl:I->bool) (cpl:I->bool) (mu:((I->real)#(I->complex))measure_space)
     (h:(I->real)#(I->complex)->complex) n (v:I).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
         (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu /\
           mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) h
     ==> ?b. !y. y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
        ==> (v IN (rpl:I->bool) ==> abs(FST y v) pow n *
          norm(measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
            ((rpl:I->bool)) (\v. FST x v * FST
              (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * h x)) <= b) /\
            (v IN (cpl:I->bool) ==> norm(SND y v) pow n *
              norm(measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
                ((rpl:I->bool)) (\v. FST x v * FST
                  (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) * h x)) <= b)`,
    REPEAT STRIP_TAC THEN
    ASSUME_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] au3_mixed_restriction_in)
        THEN
    SUBGOAL_THEN `!(f1:I->real) (f2:I->complex)
      (y:(I->real)#(I->complex)).
        sum ((rpl:I->bool)) (\w. RESTRICTION
          ((rpl:I->bool)) f1 w * FST y w) +
        sum ((cpl:I->bool)) (\w. &2 * Re(RESTRICTION
          ((cpl:I->bool)) f2 w * SND y w)) =
        sum ((rpl:I->bool)) (\w. f1 w * FST y w) + sum
          ((cpl:I->bool)) (\w. &2 * Re(f2 w * SND y w))`
            ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
       SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN `!(s:I->bool) (a:I) (f:I->real).
        sum s (\w. if w = a then f w else &0) = if a IN s then f a else &0`
          ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `sum s (\w:I. if w = a then (f:I->real) a else
        &0)` THEN
      CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN
        BETA_TAC THEN
                      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC[SUM_DELTA]]; ALL_TAC] THEN
    SUBGOAL_THEN `!(z:complex) (c:real). &0 <= c
        ==> norm z pow n * c <= abs(&2 * Re z) pow n * c + abs(&2 * Im z) pow n
          * c` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs(Re z) + abs(Im z)) pow
        n` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE;
        COMPLEX_NORM_LE_RE_IM]; ALL_TAC] THEN
      DISJ_CASES_TAC(REAL_ARITH `abs(Re z) <= abs(Im z) \/ abs(Im z) <= abs(Re
        z)`) THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= b /\ (&0:real) <= a ==> x <= a + b`);
        MATCH_MP_TAC(REAL_ARITH `x <= a /\ (&0:real) <= b ==> x <= a + b`)] THEN
      SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `h:(I->real)#(I->complex)->complex`; `(RESTRICTION
          ((rpl:I->bool)) (\w:I. if w = v then
            (&1:real) else &0),RESTRICTION ((cpl:I->bool))
              (\w:I. Cx(&0)))`; `n:num`]
                MIXED_FOURIER_TRACE_POW_DECAY) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `h:(I->real)#(I->complex)->complex`; `(RESTRICTION
          ((rpl:I->bool)) (\w:I. (&0:real)),RESTRICTION
            ((cpl:I->bool)) (\w:I. if w = v then
              Cx(&1) else Cx(&0)))`; `n:num`]
                MIXED_FOURIER_TRACE_POW_DECAY) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mu:((I->real)#(I->complex))measure_space`;
        `h:(I->real)#(I->complex)->complex`; `(RESTRICTION
          ((rpl:I->bool)) (\w:I. (&0:real)),RESTRICTION
            ((cpl:I->bool)) (\w:I. if w = v then ii
              else Cx(&0)))`; `n:num`] MIXED_FOURIER_TRACE_POW_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; REAL_MUL_LID; REAL_MUL_LZERO;
      COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                RE_CX; RE_MUL_II; REAL_MUL_RZERO; SUM_0; REAL_ADD_LID;
                  REAL_ADD_RID] THEN
    ASM_REWRITE_TAC[REAL_MUL_RNEG; REAL_ABS_NEG] THEN
    DISCH_THEN(X_CHOOSE_TAC `b3:real`) THEN DISCH_THEN(X_CHOOSE_TAC
      `b2:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    EXISTS_TAC `abs(b1:real) + abs b2 + abs b3` THEN X_GEN_TAC
      `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:(I->real)#(I->complex)`)
       THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(K ALL_TAC o SPEC
        `y:(I->real)#(I->complex)`) THEN FIRST_X_ASSUM(MP_TAC o
          SPEC `y:(I->real)#(I->complex)`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:(I->real)#(I->complex)`)
        THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`SND
        (y:(I->real)#(I->complex)) v`; `norm(measure_integral
          (mu:((I->real)#(I->complex))measure_space) (\x.
            cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool))
              (\v. FST x v * FST (y:(I->real)#(I->complex)) v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
           (y:(I->real)#(I->complex)) v))))) *
             (h:(I->real)#(I->complex)->complex) x))`]) THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_NEG] THEN REAL_ARITH_TAC]) in

  prove
   (`!(rpl:I->bool) (cpl:I->bool) mu.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)))
               (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu
   ==> !g. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
           ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\y.
               measure_integral mu
   (\x. cexp(--(Cx(&2 * pi) * ii *
     Cx(sum ((rpl:I->bool))
          (\v. FST x v * FST y v) +
      sum ((cpl:I->bool))
          (\v. &2 * Re(SND x v * SND y v))))) *
    g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`g:(I->real)#(I->complex)->complex`;
      `\(e:(I->real)#(I->complex))
        (l:((I->real)#(I->complex))list)
          (r:(I->real)#(I->complex)->complex). if e IN
            ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) then
              (\x:(I->real)#(I->complex). --(Cx(&2 * pi) * ii *
                Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e
                  v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v)))) * r
           x) else r`]
      list_RECURSION)) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `q:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!l:((I->real)#(I->complex))list.
      mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
        ((q:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l)`
            ASSUME_TAC THENL
     [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
       ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MIXED_SCHWARTZ_TRACE_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
    EXISTS_TAC `\(l:((I->real)#(I->complex))list)
      (y:(I->real)#(I->complex)). measure_integral
        (mu:((I->real)#(I->complex))measure_space) (\x.
          cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool))
            (\v. FST x v * FST y v) +
         sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
           (q:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
               x)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[] MIXED_FOURIER_HAS_VECTOR_DERIVATIVE) THEN
        ASM_REWRITE_TAC[ETA_AX];
      REPEAT GEN_TAC THEN MATCH_MP_TAC MIXED_FOURIER_SCHWARTZ_DECAY THEN
        ASM_REWRITE_TAC[ETA_AX]]);;

(* The number-field case, as an instance of the shape theorem.               *)
let MIXED_SPACE_FOURIER_SCHWARTZ = prove
 (`!(k:A ring) mu.
   number_field k /\
   haar_measure (ring_additive_group(mixed_space_ring k))
               (mixed_space_topology k) mu
   ==> !g. mixed_schwartz k g
           ==> mixed_schwartz k (\y. measure_integral mu
   (\x. cexp(--(Cx(&2 * pi) * ii *
     Cx(sum (real_infinite_places k)
          (\v. FST x v * FST y v) +
      sum (complex_infinite_places k)
          (\v. &2 * Re(SND x v * SND y v))))) *
    g x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE;
              MIXED_SCHWARTZ_SHAPE] THEN
  STRIP_TAC THEN MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ THEN
  ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE]);;

(* For a number field k, a Schwartz function g on the mixed space, a         *)
(* fractional ideal J and an injective enumeration E of the trace dual of    *)
(* J, the norms of the Fourier transform of g times a character at the       *)
(* points E n are summable.                                                  *)
let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE =
  (* APT_MIXED_SPACE_MUL, APT_MIXED_SCHWARTZ_SCALE and APT_MIXED_SPACE_UNIT
     are copies of local lets of ADELIC_PURE_TENSOR_MUL_UNIT in
     FLT/adelicschwartz.ml (here the numerals of the REAL_ARITH in
     APT_MIXED_SPACE_UNIT are typed :real). *)
  let APT_MIXED_SPACE_MUL = prove
   (`!(k:A ring) x y.
       ring_mul (mixed_space_ring k) x y =
       (RESTRICTION (real_infinite_places k) (\v. FST x v * FST y v),
        RESTRICTION (complex_infinite_places k) (\v. SND x v * SND y v))`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in
  let APT_MIXED_SCHWARTZ_SCALE = prove
   (`!(k:A ring) g m.
       mixed_schwartz k g /\ m IN ring_carrier(mixed_space_ring k) /\
       (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
       (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))
       ==> mixed_schwartz k (\x. g(ring_mul (mixed_space_ring k) m x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(((A->real)->real)#((A->real)->complex))list->
                       ((A->real)->real)#((A->real)->complex)->complex`
       STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\l x. (d:(((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex)
                       (MAP (\e. ring_mul (mixed_space_ring k) m e) l)
                       (ring_mul (mixed_space_ring k) m x)` THEN
    ASM_REWRITE_TAC[MAP] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`;
        `e:((A->real)->real)#((A->real)->complex)`;
        `x:((A->real)->real)#((A->real)->complex)`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`MAP (\e. ring_mul (mixed_space_ring k) m e)
             (l:(((A->real)->real)#((A->real)->complex))list)`;
        `ring_mul (mixed_space_ring k) m
                  (e:((A->real)->real)#((A->real)->complex))`;
        `ring_mul (mixed_space_ring k) m
                  (x:((A->real)->real)#((A->real)->complex))`]) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[APT_MIXED_SPACE_MUL; FST; SND; PAIR_EQ;
                  RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (CONV_TAC REAL_RING ORELSE CONV_TAC COMPLEX_RING);
      MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`; `n:num`;
        `v:A->real`] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL
       [`MAP (\e. ring_mul (mixed_space_ring k) m e)
             (l:(((A->real)->real)#((A->real)->complex))list)`;
        `n:num`; `v:A->real`]) THEN
      EXISTS_TAC `if v IN real_infinite_places (k:A ring)
                  then b / abs(FST (m:((A->real)->real)#((A->real)->complex)) v)
                           pow n
                  else b / norm(SND m v) pow n` THEN
      X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (mixed_space_ring k)
         (m:((A->real)->real)#((A->real)->complex)) x`) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      SIMP_TAC[APT_MIXED_SPACE_MUL; RESTRICTION] THEN
      REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      TRY STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; GSYM REAL_ABS_NZ;
                   COMPLEX_NORM_NZ; complex_infinite_places; IN_DIFF] THEN
      FIRST_X_ASSUM(MP_TAC o check (free_in `b:real` o concl)) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
      REAL_ARITH_TAC]) in
  let APT_MIXED_SPACE_UNIT = prove
   (`!(k:A ring) m.
       ring_unit (mixed_space_ring k) m
       ==> (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
           (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))`,
    REWRITE_TAC[ring_unit] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m':((A->real)->real)#((A->real)->complex)`
      STRIP_ASSUME_TAC o CONJUNCT2) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[APT_MIXED_SPACE_MUL] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[REAL_MUL_LZERO; COMPLEX_MUL_LZERO; CX_INJ;
                  REAL_ARITH `~(&0:real = &1)`]) in
  let FDL_DUAL_DENOMINATOR = prove
   (`!(k:A ring) (J:A->bool).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
               !x. x IN ring_carrier k /\
                   (!y. y IN J
                        ==> ?n. algebra_trace (subfield_generated k {},k) I
                                  (ring_mul k x y) = ring_of_int k n)
                   ==> ring_mul k d x IN ring_carrier(ring_of_integers k)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[fractional_ideal; I_THM; IMAGE_I;
      RING_OF_INTEGERS] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x0:A. x0 IN J /\ ~(x0 = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
        `I:A->A`] NUMBER_FIELD_CODIFFERENT_FRACTIONAL) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]
      THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
         `I:A->A`] RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
        `I:A->A`] RING_OF_INTEGERS_SUBSET_CODIFFERENT) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]
      THEN
    REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; SUBSET; IN_ELIM_THM]
      THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM]) THEN
    SUBGOAL_THEN `ring_mul k d (x0:A) IN J /\
                  ring_mul k d x0 IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (e:A) (ring_mul k d x0)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL] THEN ASM_MESON_TAC[];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul k (ring_mul k (e:A) (ring_mul k d x0)) x =
                    ring_mul k e (ring_mul k (ring_mul k d x0) x)` SUBST1_TAC
                      THENL
       [ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        free_in `e:A` (concl th) && is_forall (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul k (ring_mul k (ring_mul k d x0) x) (y:A) =
                    ring_mul k x (ring_mul k y (ring_mul k d x0))` SUBST1_TAC
                      THENL
       [ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_SYM; RING_MUL]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (y:A) (ring_mul k d x0)`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS]]) in
  let FDL_INTEGER_SUM_BOUND = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ mixed_schwartz k g
       ==> ?B. !t. FINITE t /\ t SUBSET ring_carrier(ring_of_integers k)
                   ==> sum t (\a. norm(g(mixed_space_map k
                                          (infinite_adele_map k a)))) <= B`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `w = \a:A.
      norm((g:((A->real)->real)#((A->real)->complex)->complex)
                     (mixed_space_map k (infinite_adele_map k a)))` THEN
    SUBGOAL_THEN `!a:A. &0 <= (w:A->real) a` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    ASM_CASES_TAC `FINITE(ring_carrier(ring_of_integers(k:A ring)))` THENL
     [EXISTS_TAC `sum (ring_carrier(ring_of_integers(k:A ring))) w` THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `ring_carrier(ring_of_integers(k:A ring))`
      COUNTABLE_AS_INJECTIVE_IMAGE) THEN
    ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS; INFINITE] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!n. (q:num->A) n IN ring_carrier(ring_of_integers k) /\
                      q n IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `g:((A->real)->real)#((A->real)->complex)->complex`;
      `ring_0(mixed_space_ring(k:A ring))`; `q:num->A`]
      MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_add (mixed_space_ring k) (ring_0(mixed_space_ring k))
            (mixed_space_map k (infinite_adele_map k ((q:num->A) n))) =
          mixed_space_map k (infinite_adele_map k (q n))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_ADD_LZERO THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `real_summable (from 0) (\n. (w:A->real) ((q:num->A) n))`
    ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `real_infsum (from 0) (\n. (w:A->real) ((q:num->A) n))` THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `t = IMAGE (q:num->A) {n | q n IN t}` SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(t:A->bool) SUBSET IMAGE (f:num->A) (:num)
        ==> t = IMAGE f {n | f n IN t}`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {n | (q:num->A) n IN t}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num` o REWRITE_RULE[IN_ELIM_THM]) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (from 0 INTER (0..M)) (\n. (w:A->real) ((q:num->A) n))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN BETA_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_INTER; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_FROM; IN_NUMSEG; LE_0; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_SIMP_TAC[]]) in
  let FDL_DUAL_SUM = prove
   (`!(k:A ring) (h:((A->real)->real)#((A->real)->complex)->complex)
      (J:A->bool) (E:num->A).
       number_field k /\ mixed_schwartz k h /\
       fractional_ideal (ring_of_integers k,k) I J /\
       IMAGE E (:num) =
       {x | x IN ring_carrier k /\
            !y. y IN J
                ==> ?n. algebra_trace (subfield_generated k {},k) I
                          (ring_mul k x y) = ring_of_int k n} /\
       (!i j. E i = E j ==> i = j)
       ==> real_summable (from 0)
            (\n. norm(h(mixed_space_map k (infinite_adele_map k (E n)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`] FDL_DUAL_DENOMINATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit k (d:A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (E:num->A) n IN ring_carrier k /\
          (!y. y IN J
               ==> ?m. algebra_trace (subfield_generated k {},k) I
                         (ring_mul k (E n) y) = ring_of_int k m)`
    ASSUME_TAC THENL
     [GEN_TAC THEN SUBGOAL_THEN `(E:num->A) n IN IMAGE E (:num)` MP_TAC THENL
       [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (E:num->A) n IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_mul k d ((E:num->A) n) IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> ring_mul k (ring_inv k d) (ring_mul k d x) = x`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b:A. a IN ring_carrier k /\ b IN ring_carrier k
              ==> ring_mul (mixed_space_ring k)
                    (mixed_space_map k (infinite_adele_map k a))
                    (mixed_space_map k (infinite_adele_map k b)) =
                  mixed_space_map k (infinite_adele_map k (ring_mul k a b))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k (ring_inv k (d:A))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_MIXED_SPACE_MAP] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP] THEN
      ASM_SMT_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> ring_mul (mixed_space_ring k)
                  (mixed_space_map k (infinite_adele_map k (ring_inv k d)))
                  (mixed_space_map k (infinite_adele_map k (ring_mul k d x))) =
                mixed_space_map k (infinite_adele_map k x)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
    ABBREV_TAC
     `m = mixed_space_map k (infinite_adele_map k (ring_inv k (d:A)))` THEN
    SUBGOAL_THEN
     `mixed_schwartz k (\z. (h:((A->real)->real)#((A->real)->complex)->complex)
                              (ring_mul (mixed_space_ring k) m z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC APT_MIXED_SCHWARTZ_SCALE THEN
      ASM_SMT_TAC[ring_unit; APT_MIXED_SPACE_UNIT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\z. (h:((A->real)->real)#((A->real)->complex)->complex)
             (ring_mul (mixed_space_ring k) m z)`] FDL_INTEGER_SUM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(ISPECL
     [`\n. norm((h:((A->real)->real)#((A->real)->complex)->complex)
                 (mixed_space_map k (infinite_adele_map k ((E:num->A) n))))`;
      `0`; `B:real`] REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `M:num` THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (IMAGE (\n. ring_mul k d ((E:num->A) n)) (0..M))
          (\a. norm((h:((A->real)->real)#((A->real)->complex)->complex)
                    (ring_mul (mixed_space_ring k) m
                       (mixed_space_map k (infinite_adele_map k a)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o BETA_RULE o
        SPEC `IMAGE (\n. ring_mul k d ((E:num->A) n)) (0..M)`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) mu (g:((A->real)->real)#((A->real)->complex)->complex)
      (J:A->bool) (E:num->A) (t:((A->real)->real)#((A->real)->complex)).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       mixed_schwartz k g /\
       fractional_ideal (ring_of_integers k,k) I J /\
       IMAGE E (:num) =
       {x | x IN ring_carrier k /\
            !y. y IN J
                ==> ?n. algebra_trace (subfield_generated k {},k) I
                          (ring_mul k x y) = ring_of_int k n} /\
       (!i j. E i = E j ==> i = j)
       ==> real_summable (from 0)
            (\n. norm
              (measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v *
                                      FST (mixed_space_map k
                                            (infinite_adele_map k (E n))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v *
                                      SND (mixed_space_map k
                                            (infinite_adele_map k (E n)))
                                          v))))) * g x) *
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                         (\v. FST t v *
                              FST (mixed_space_map k
                                    (infinite_adele_map k (E n))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND t v *
                                      SND (mixed_space_map k
                                            (infinite_adele_map k (E n)))
                                          v))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\y:((A->real)->real)#((A->real)->complex).
         measure_integral mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST x v * FST y v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND y v))))) *
               (g:((A->real)->real)#((A->real)->complex)->complex) x)`;
      `J:A->bool`; `E:num->A`] FDL_DUAL_SUM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MIXED_SPACE_FOURIER_SCHWARTZ]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* A nontrivial adelic additive character of a number field is, on the       *)
(* infinite adeles, the standard character twisted by a nonzero element of   *)
(* the field.                                                                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD =
  let msi_tr_sum = prove
   (`!(k:A ring) z.
       number_field k /\ z IN ring_carrier(infinite_adele_ring k)
       ==> sum (complex_embeddings k) (\g. Re(z g)) =
           sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
           sum (complex_infinite_places k)
               (\v. &2 * Re(SND(mixed_space_map k z) v))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                   `\h:A->complex. Re((z:(A->complex)->complex) h)`;
                   `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
           SUM_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `infinite_places(k:A ring) =
      real_infinite_places k UNION complex_infinite_places k /\
      DISJOINT (real_infinite_places k) (complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[complex_infinite_places] THEN
      MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places(k:A ring))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
     ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
    THENL
     [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
       [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; SUM_SING];
      SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
       [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; REAL_ADD_RID] THEN
      SUBGOAL_THEN
       `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
        cnj(z s)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[RE_CNJ] THEN REAL_ARITH_TAC]]) in

  let msi_ac_split = prove
   (`!(k:A ring) psi x.
       adelic_additive_character k psi /\ x IN ring_carrier(adele_ring k)
       ==> psi x =
           psi(FST x,ring_0 (finite_adele_ring (ring_of_integers k))) *
           psi(ring_0 (infinite_adele_ring k),SND x)`,
    REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `FST x IN ring_carrier(infinite_adele_ring(k:A ring)) /\
      SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `x IN ring_carrier(adele_ring(k:A ring))` THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x = ring_add (adele_ring k)
            (FST x,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
            (ring_0 (infinite_adele_ring k),SND x)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[adele_ring; PROD_RING] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; PAIR];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      ASM_REWRITE_TAC[RING_0]]) in

  let msi_char_r = prove
   (`!chi:real->complex.
       continuous_map (euclideanreal,euclidean) chi /\
       (!x. norm(chi x) = &1) /\
       (!x y. chi(x + y) = chi x * chi y)
       ==> ?c. !x:real. chi x = cexp(Cx(&2 * pi * c * x) * ii)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `(chi:real->complex) o drop`
      CONTINUOUS_ADDITIVE_CHARACTER_EQ_CEXP_LINEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[o_THM; DROP_ADD; GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                      GSYM CONTINUOUS_MAP_DROP_EQ];
      DISCH_THEN(X_CHOOSE_THEN `l:real^1->real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `(l:real^1->real)(lift(&1))` THEN X_GEN_TAC `x:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN REWRITE_TAC[o_THM;
      LIFT_DROP] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(l:real^1->real)(lift x) = x * l(lift(&1))` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `lift(&1)`] o MATCH_MP
       LINEAR_CMUL) THEN
      REWRITE_TAC[o_THM; GSYM LIFT_CMUL; LIFT_EQ; REAL_MUL_RID];
      REWRITE_TAC[REAL_MUL_AC]]) in

  let msi_char_c = prove
   (`!chi:complex->complex.
       continuous_map (euclidean,euclidean) chi /\
       (!z. norm(chi z) = &1) /\
       (!z w. chi(z + w) = chi z * chi w)
       ==> ?a b. !z. chi z = cexp(Cx(&2 * pi * (a * Re z + b * Im z)) * ii)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `chi:complex->complex`
      CONTINUOUS_ADDITIVE_CHARACTER_EQ_CEXP_LINEAR) THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:complex->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(!x y. (l:complex->real)(x + y) = l x + l y) /\
      (!c x. l(c % x) = c * l x)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [linear]) THEN
      REWRITE_TAC[o_THM; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`(l:complex->real)(Cx(&1))`; `(l:complex->real)
      ii`] THEN
    X_GEN_TAC `z:complex` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(l:complex->real) z = l(Cx(&1)) * Re z + l ii * Im z`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    SUBGOAL_THEN `z = Re z % Cx(&1) + Im z % ii`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE_CX; IM_CX;
                  RE_II; IM_II] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]) in

  let msi_char_prod = prove
   (`!(R:B ring) (S:K->bool) (h:(K->B)->complex).
       FINITE S /\
       (!x y. x IN ring_carrier(product_ring S (\v. R)) /\
              y IN ring_carrier(product_ring S (\v. R))
              ==> h(ring_add (product_ring S (\v. R)) x y) = h x * h y) /\
       h(ring_0(product_ring S (\v. R))) = Cx(&1)
       ==> !x. x IN ring_carrier(product_ring S (\v. R))
               ==> h x = cproduct S (\v. h(RESTRICTION S
                           (\u. if u = v then x v else ring_0 R)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `EXTENSIONAL S (x:K->B) /\ !u. u IN S ==> x u IN ring_carrier
      R`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `x IN ring_carrier(product_ring S (\v:K. R:B ring))` THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!tt. FINITE tt ==> tt SUBSET S ==>
          (h:(K->B)->complex)
            (RESTRICTION S (\u. if u IN tt then x u else ring_0 R)) =
          cproduct tt (\v. h(RESTRICTION S (\u. if u = v then x v else ring_0
            R)))`
    (MP_TAC o SPEC `S:K->bool`) THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
        SUBGOAL_THEN `RESTRICTION S (\u:K. ring_0 R:B) =
                      ring_0(product_ring S (\v. R))` SUBST1_TAC THENL
         [REWRITE_TAC[PRODUCT_RING]; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `tt:K->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
      SUBGOAL_THEN
       `RESTRICTION S (\u. if u = a then x a else ring_0 R) IN
        ring_carrier(product_ring S (\v:K. R:B ring)) /\
        RESTRICTION S (\u. if u IN tt then x u else ring_0 R) IN
        ring_carrier(product_ring S (\v:K. R:B ring))`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        CONJ_TAC THEN X_GEN_TAC `u:K` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `RESTRICTION S (\u. if u IN a INSERT tt then x u else ring_0 R) =
        ring_add (product_ring S (\v:K. R:B ring))
         (RESTRICTION S (\u. if u = a then x a else ring_0 R))
         (RESTRICTION S (\u. if u IN tt then x u else ring_0 R))`
      SUBST1_TAC THENL
       [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `u:K` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
        ASM_CASES_TAC `u:K = a` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO; RING_0];
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]];
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `S:K->bool` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; SIMP_TAC[RESTRICTION]]]) in

  let msi_char_coords = prove
   (`!(k:A ring) chi.
       continuous_map (mixed_space_topology k,euclidean) chi /\
       (!p. p IN ring_carrier(mixed_space_ring k) ==> norm(chi p) = &1) /\
       (!p q. p IN ring_carrier(mixed_space_ring k) /\
              q IN ring_carrier(mixed_space_ring k)
              ==> chi(ring_add (mixed_space_ring k) p q) = chi p * chi q)
       ==> (?c. !v. v IN real_infinite_places k
                    ==> !r. chi(RESTRICTION (real_infinite_places k)
                                  (\u. if u = v then r else &0),
                                RESTRICTION (complex_infinite_places k)
                                  (\u. Cx(&0))) =
                            cexp(Cx(&2 * pi * c v * r) * ii)) /\
           (?a b. !w. w IN complex_infinite_places k
                      ==> !z. chi(RESTRICTION (real_infinite_places k) (\u. &0),
                                  RESTRICTION (complex_infinite_places k)
                                    (\u. if u = w then z else Cx(&0))) =
                              cexp(Cx(&2 * pi * (a w * Re z + b w * Im z)) *
                              ii))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!f g. (RESTRICTION (real_infinite_places k) f,
             RESTRICTION (complex_infinite_places k) g) IN
            ring_carrier(mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f1 g1 f2 g2.
        ring_add (mixed_space_ring (k:A ring))
         (RESTRICTION (real_infinite_places k) f1,
          RESTRICTION (complex_infinite_places k) g1)
         (RESTRICTION (real_infinite_places k) f2,
          RESTRICTION (complex_infinite_places k) g2) =
        (RESTRICTION (real_infinite_places k) (\u. f1 u + f2 u),
         RESTRICTION (complex_infinite_places k) (\u. g1 u + g2 u))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; PAIR_EQ; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f1 g1 f2 g2.
        (chi:((A->real)->real)#((A->real)->complex)->complex)
           (RESTRICTION (real_infinite_places k)
              (\u. (f1:(A->real)->real) u + f2 u),
            RESTRICTION (complex_infinite_places (k:A ring))
              (\u. (g1:(A->real)->complex) u + g2 u)) =
        chi(RESTRICTION (real_infinite_places k) f1,
            RESTRICTION (complex_infinite_places k) g1) *
        chi(RESTRICTION (real_infinite_places k) f2,
            RESTRICTION (complex_infinite_places k) g2)`
    (LABEL_TAC "add2") THENL
     [REPEAT GEN_TAC THEN FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THENL
     [MATCH_MP_TAC msi_char_r; MATCH_MP_TAC msi_char_c] THEN
    ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
       EXISTS_TAC `mixed_space_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
       REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
                   CONTINUOUS_MAP_COMPONENTWISE] THEN
       REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
       CONJ_TAC THEN X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
       ASM_REWRITE_TAC[RESTRICTION] THEN
       ASM_CASES_TAC `u:A->real = v` THEN
       ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                   TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV];
       REPEAT GEN_TAC THEN
       USE_THEN "add2" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
       AP_TERM_TAC THEN BETA_TAC THEN
       REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
       REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
       REWRITE_TAC[REAL_ADD_RID; COMPLEX_ADD_RID]])) in

  let msi_char_mixed = prove
   (`!(k:A ring) chi.
       number_field k /\
       continuous_map (mixed_space_topology k,euclidean) chi /\
       (!p. p IN ring_carrier(mixed_space_ring k) ==> norm(chi p) = &1) /\
       (!p q. p IN ring_carrier(mixed_space_ring k) /\
              q IN ring_carrier(mixed_space_ring k)
              ==> chi(ring_add (mixed_space_ring k) p q) = chi p * chi q)
       ==> ?t. t IN ring_carrier(mixed_space_ring k) /\
               !p. p IN ring_carrier(mixed_space_ring k)
                   ==> chi p =
                       cexp(Cx(&2 * pi *
                          (sum (real_infinite_places k) (\v. FST t v * FST p v)
                            +
                           sum (complex_infinite_places k)
                               (\v. &2 * Re(SND t v * SND p v)))) * ii)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "norm") (LABEL_TAC "add")))) THEN
    MP_TAC(SPECL [`k:A ring`;
       `chi:((A->real)->real)#((A->real)->complex)->complex`]
      msi_char_coords) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:(A->real)->real`)
      (X_CHOOSE_THEN `a:(A->real)->real` (X_CHOOSE_TAC
        `b:(A->real)->real`))) THEN
    SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `infinite_places (k:A ring)` THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES; REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f g. (RESTRICTION (real_infinite_places k) f,
             RESTRICTION (complex_infinite_places k) g) IN
            ring_carrier(mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f1 g1 f2 g2.
        ring_add (mixed_space_ring (k:A ring))
         (RESTRICTION (real_infinite_places k) f1,
          RESTRICTION (complex_infinite_places k) g1)
         (RESTRICTION (real_infinite_places k) f2,
          RESTRICTION (complex_infinite_places k) g2) =
        (RESTRICTION (real_infinite_places k) (\u. f1 u + f2 u),
         RESTRICTION (complex_infinite_places k) (\u. g1 u + g2 u))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; PAIR_EQ; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f1 g1 f2 g2.
        (chi:((A->real)->real)#((A->real)->complex)->complex)
           (RESTRICTION (real_infinite_places k)
              (\u. (f1:(A->real)->real) u + f2 u),
            RESTRICTION (complex_infinite_places (k:A ring))
              (\u. (g1:(A->real)->complex) u + g2 u)) =
        chi(RESTRICTION (real_infinite_places k) f1,
            RESTRICTION (complex_infinite_places k) g1) *
        chi(RESTRICTION (real_infinite_places k) f2,
            RESTRICTION (complex_infinite_places k) g2)`
    (LABEL_TAC "add2") THENL
     [REPEAT GEN_TAC THEN FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi:((A->real)->real)#((A->real)->complex)->complex)
        (RESTRICTION (real_infinite_places k) (\u. &0),
         RESTRICTION (complex_infinite_places (k:A ring)) (\u. Cx(&0))) =
      Cx(&1)` (LABEL_TAC "one") THENL
     [USE_THEN "add2" (MP_TAC o SPECL
       [`\u:A->real. (&0:real)`; `\u:A->real. Cx(&0)`; `\u:A->real. (&0:real)`;
        `\u:A->real. Cx(&0)`]) THEN
      BETA_TAC THEN REWRITE_TAC[REAL_ADD_RID; COMPLEX_ADD_RID] THEN
      USE_THEN "norm" (MP_TAC o SPEC
       `(RESTRICTION (real_infinite_places k) (\u:A->real. (&0:real)),
         RESTRICTION (complex_infinite_places (k:A ring))
            (\u:A->real. Cx(&0)))`) THEN
      MP_TAC(ISPEC `mixed_space_ring (k:A ring)` RING_0) THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
                  REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `!z. norm z = &1 ==> z = z * z ==> z = Cx(&1)`
       (fun th -> MATCH_ACCEPT_TAC th) THEN
      GEN_TAC THEN ASM_CASES_TAC `z = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_OF_NUM_EQ;
                      ARITH_EQ] THEN
      DISCH_TAC THEN POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    EXISTS_TAC `(RESTRICTION (real_infinite_places k) (c:(A->real)->real),
                 RESTRICTION (complex_infinite_places (k:A ring))
                   (\w. Cx(a w / &2) - ii * Cx(b w / &2)))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:(A->real)->real`; `y:(A->real)->complex`] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                IN_CARTESIAN_PRODUCT; FST; SND] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:(A->real)->real,y:(A->real)->complex) =
                  (RESTRICTION (real_infinite_places (k:A ring)) x,
                           RESTRICTION (complex_infinite_places k) y)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THENL
       [EXISTS_TAC `real_infinite_places (k:A ring)`;
        EXISTS_TAC `complex_infinite_places (k:A ring)`] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      (CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; SIMP_TAC[RESTRICTION]]);
      ALL_TAC] THEN
    USE_THEN "add2" (MP_TAC o SPECL
     [`x:(A->real)->real`; `\u:A->real. Cx(&0)`; `\u:A->real. (&0:real)`;
      `y:(A->real)->complex`]) THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ADD_RID; COMPLEX_ADD_LID; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cproduct (real_infinite_places k)
        (\v. cexp(Cx(&2 * pi * c v * x v) * ii)) *
      cproduct (complex_infinite_places (k:A ring))
        (\w. cexp(Cx(&2 * pi * (a w * Re(y w) + b w * Im(y w))) * ii))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[GSYM CEXP_VSUM; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_CX] THEN
      REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB; GSYM CX_ADD] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
      BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[complex_mul; RE; IM; RE_SUB; IM_SUB; RE_CX; IM_CX;
                  RE_II; IM_II] THEN
      REAL_ARITH_TAC] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `real_infinite_places (k:A ring)`;
        `\f. (chi:((A->real)->real)#((A->real)->complex)->complex)
               (RESTRICTION (real_infinite_places k) f,
                RESTRICTION (complex_infinite_places k) (\u:A->real. Cx(&0)))`]
        msi_char_prod) THEN
      REWRITE_TAC[PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                  RESTRICTION_IDEMP] THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->real`] THEN
        DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "add2" (fun th -> REWRITE_TAC[REWRITE_RULE[COMPLEX_ADD_RID]
         (BETA_RULE(SPECL [`x1:(A->real)->real`; `\u:A->real. Cx(&0)`;
                           `x2:(A->real)->real`; `\u:A->real. Cx(&0)`] th))]);
        DISCH_THEN(MP_TAC o SPEC `x:(A->real)->real`) THEN
        ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
        X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`complex_ring`; `complex_infinite_places (k:A ring)`;
        `\g. (chi:((A->real)->real)#((A->real)->complex)->complex)
               (RESTRICTION (real_infinite_places k) (\u:A->real. &0),
                RESTRICTION (complex_infinite_places k) g)`]
        msi_char_prod) THEN
      REWRITE_TAC[PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                  RESTRICTION_IDEMP] THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC
          [`y1:(A->real)->complex`; `y2:(A->real)->complex`] THEN
        DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "add2" (fun th -> REWRITE_TAC[REWRITE_RULE[REAL_ADD_RID]
         (BETA_RULE(SPECL [`\u:A->real. (&0:real)`; `y1:(A->real)->complex`;
                           `\u:A->real. (&0:real)`;
                           `y2:(A->real)->complex`] th))]);
        DISCH_THEN(MP_TAC o SPEC `y:(A->real)->complex`) THEN
        ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
        X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_SIMP_TAC[]]]) in

  let msi_inf_char = prove
   (`!(k:A ring) psi.
       number_field k /\ adelic_additive_character k psi
       ==> ?t. t IN ring_carrier(mixed_space_ring k) /\
               !z. z IN ring_carrier(infinite_adele_ring k)
                   ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) =
                       cexp(Cx(&2 * pi *
                          (sum (real_infinite_places k)
                               (\v. FST t v * FST(mixed_space_map k z) v) +
                           sum (complex_infinite_places k)
                               (\v. &2 * Re(SND t v *
                                            SND(mixed_space_map k z) v)))) *
                            ii)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
        (CONJUNCT2 th))) THEN
    X_CHOOSE_THEN
     `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
     STRIP_ASSUME_TAC (ISPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\p. (psi(
          (G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) p,
                ring_0(finite_adele_ring(ring_of_integers(k:A ring))))
            :complex)`] msi_char_mixed) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\p. (psi(
          (G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) p,
                     ring_0(finite_adele_ring(ring_of_integers(k:A ring))))
                :complex)) =
          psi o (\p. G p,ring_0(finite_adele_ring(ring_of_integers k)))`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; ETA_AX] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
        ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                     RING_0];
        X_GEN_TAC `p:((A->real)->real)#((A->real)->complex)` THEN
        DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
        EXISTS_TAC `k:A ring` THEN
        ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0];
        MAP_EVERY X_GEN_TAC
         [`p:((A->real)->real)#((A->real)->complex)`;
          `q:((A->real)->real)#((A->real)->complex)`] THEN
        STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN
         `ring_add (mixed_space_ring k) p q =
          mixed_space_map (k:A ring)
           (ring_add (infinite_adele_ring k) (G p) (G q))`
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) p,
           ring_0(finite_adele_ring(ring_of_integers(k:A ring)))`;
          `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) q,
           ring_0(finite_adele_ring(ring_of_integers(k:A ring)))`]) THEN
        ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO]];
      DISCH_THEN(X_CHOOSE_THEN `t:((A->real)->real)#((A->real)->complex)`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t:((A->real)->real)#((A->real)->complex)` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:(A->complex)->complex` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `mixed_space_map (k:A ring) z`) THEN
      ASM_SIMP_TAC[]]) in

  let msi_re_pow2 = prove
   (`!w. norm w = &1 /\ (!n. &1 / &2 < Re(w pow (2 EXP n))) ==> w = Cx(&1)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. norm(w pow (2 EXP n)) = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_POW; REAL_POW_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. &3 pow n * (&1 - Re w) <= &1 - Re(w pow (2 EXP n))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[EXP; real_pow; COMPLEX_POW_1] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      POP_ASSUM MP_TAC THEN
      MP_TAC(SPEC `n:num` (ASSUME `!n. &1 / &2 < Re(w pow (2 EXP n))`)) THEN
      MP_TAC(SPEC `n:num` (ASSUME `!n. norm(w pow (2 EXP n)) = &1`)) THEN
      REWRITE_TAC[EXP; real_pow] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      SPEC_TAC(`(w:complex) pow (2 EXP n)`,`u:complex`) THEN GEN_TAC THEN
      MP_TAC(SPEC `u:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
      MP_TAC(SPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[COMPLEX_POW_2; complex_mul; RE] THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (&1 - Re u) * (&2 * Re u - &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `norm(u:complex) pow 2 = Re u pow 2 + Im u pow 2` THEN
      ASM_REWRITE_TAC[REAL_POW_2] THEN UNDISCH_TAC
       `&3 pow n * (&1 - Re w) <= &1 - Re(u:complex)` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&1 - Re w <= &0` THENL
     [MP_TAC(SPEC `w:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
      MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN STRIP_TAC THEN
      SUBGOAL_THEN `Re w = &1` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      CONV_TAC REAL_RING;
      MP_TAC(ISPECL [`(&3:real)`; `(&1 / &2) / (&1 - Re w)`] REAL_ARCH_POW) THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ;
                   REAL_ARITH `~((x:real) <= &0) ==> &0 < x`] THEN
      MP_TAC(SPEC `n:num` (ASSUME `!n. &1 / &2 < Re(w pow (2 EXP n))`)) THEN
      MP_TAC(SPEC `n:num` (ASSUME
       `!n. &3 pow n * (&1 - Re w) <= &1 - Re(w pow (2 EXP n))`)) THEN
      REAL_ARITH_TAC]) in

  let msi_common_elt = prove
   (`!(r:A ring) S.
       integral_domain r /\ FINITE S /\
       (!P. P IN S ==> ring_ideal r P /\ ~(P = {ring_0 r}))
       ==> ?c. c IN ring_carrier r /\ ~(c = ring_0 r) /\
               !P. P IN S ==> c IN P`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `ring_1 r:A` THEN
      ASM_MESON_TAC[RING_1; integral_domain];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `S:(A->bool)->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?p:A. p IN P /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] IN_RING_IDEAL_0) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul r c p:A` THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; IN_RING_IDEAL_LMUL] THEN
    ASM_MESON_TAC[IN_RING_IDEAL_RMUL]) in

  let msi_open_mult =
    (* local copy of ADIC_COMPLETION_RING_MAP_IN_IDEAL_POW, localrings.ml *)
    (* Local copy of ADIC_COMPLETION_RING_MAP_IN_IDEAL_POW, localrings.ml line
      6122
       (localrings.ml is not in the needs chain of this file). *)
    let acm_pow = prove
     (`!(r:A ring) j n a.
            noetherian_ring r /\ ring_ideal r j /\ a IN ring_carrier r
            ==> (adic_completion_ring_map r j a IN
                 ideal_pow (adic_completion_ring r j)
                  (ideal_generated (adic_completion_ring r j)
                    (IMAGE (adic_completion_ring_map r j) j)) n <=>
                 a IN ideal_pow r j n)`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `adic_completion_ring_map r j (a:A) IN
        ring_carrier(adic_completion_ring r j)`
      (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
        ALL_TAC] THEN
      REWRITE_TAC[adic_completion_ring_map] THEN
      MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]) in
    prove
   (`!(r:A ring) (k:B ring) h
      (U:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool).
       dedekind_domain r /\ field_of_fractions (r,k) h /\
       open_in (finite_adele_topology r) U /\
       ring_0 (finite_adele_ring r) IN U
       ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
               !a. a IN ideal_generated r {d}
                   ==> finite_adele_map (r,k) h (h a) IN U`,
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `open_in (finite_adele_topology r)
      (U:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
    ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0(finite_adele_ring (r:A ring))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
     `v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
     STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `S = {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
            ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
              IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier (adic_completion_ring r P)))}` THEN
    SUBGOAL_THEN `FINITE(S:(A->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. ?n. prime_ideal r P /\ ~(P = {ring_0 r})
              ==> !N z.
                   n <= N /\
                   z IN ring_carrier
                         (fraction_ring(adic_completion_ring (r:A ring) P)) /\
                   ring_sub (fraction_ring(adic_completion_ring r P))
                    (ring_0(finite_adele_ring r) P) z IN
                   IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ideal_pow (adic_completion_ring r P)
                           (ideal_generated (adic_completion_ring r P)
                             (IMAGE (adic_completion_ring_map r P) P)) N)
                   ==> z IN
                       (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)
                          ->bool) P`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN
      ASM_CASES_TAC `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `ring_0(finite_adele_ring (r:A ring)) IN
        cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)` THEN
      ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:(A->bool)->num` (LABEL_TAC "n"))] THEN
    MP_TAC(ISPEC `IMAGE (n:(A->bool)->num) S` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
    MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`] msi_common_elt) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN EXPAND_TAC "S" THEN
      SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_pow r c N:A` THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN ring_carrier r /\ !P. P IN S ==> a IN ideal_pow r P N`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED;
                      SUBSET];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        UNDISCH_TAC `(a:A) IN ideal_generated r {ring_pow r c N}` THEN
        SPEC_TAC(`a:A`,`a:A`) THEN REWRITE_TAC[GSYM SUBSET] THEN
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET] THEN
        MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(P:A->bool) IN S` THEN EXPAND_TAC "S" THEN
        SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[finite_adele_map; REWRITE_RULE[IN]
       RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; o_THM] THEN
    SUBGOAL_THEN
     `adic_completion_ring_map r P (a:A) IN
      ring_carrier(adic_completion_ring r P)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `(v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
      IMAGE (ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a})
            (ring_carrier (adic_completion_ring r P))` THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(P:A->bool) IN S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REMOVE_THEN "n" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`N:num`;
      `ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r P) a}
        (adic_completion_ring_map r P (a:A))`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `{a | ring_regular (adic_completion_ring (r:A ring) P) a}`]
     RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `adic_completion_ring (r:A ring) P` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_0]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ASM_SIMP_TAC[acm_pow;
                   DEDEKIND_IMP_NOETHERIAN; PRIME_IMP_RING_IDEAL]]) in

  let msi_fin_triv = prove
   (`!(k:A ring) psi.
       number_field k /\ adelic_additive_character k psi
       ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
               !a. a IN ideal_generated (ring_of_integers k) {d}
                   ==> psi(ring_0(infinite_adele_ring k),
                           finite_adele_map (ring_of_integers k,k) I a) =
                       Cx(&1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
        (CONJUNCT2 th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
    SUBGOAL_THEN
     `continuous_map (finite_adele_topology(ring_of_integers k),euclidean)
        (\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex)) =
        psi o (\y. ring_0(infinite_adele_ring k),y)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID] THEN
      MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
      SIMP_TAC[topological_ring; CONTINUOUS_MAP_CONST; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
      `{y | y IN topspace(finite_adele_topology(ring_of_integers(k:A ring))) /\
            (\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
               (psi(ring_0(infinite_adele_ring k),y):complex)) y IN
            {z | &1 / &2 < Re z}}`] msi_open_mult) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `euclidean:complex topology` THEN
        ASM_REWRITE_TAC[GSYM OPEN_IN; REWRITE_RULE[real_gt]
          OPEN_HALFSPACE_RE_GT];
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_0] THEN
        UNDISCH_TAC `(psi:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                         complex)
                     (ring_0(adele_ring k)) = Cx(&1)` THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:A` THEN
    RULE_ASSUM_TAC(BETA_RULE o REWRITE_RULE[RING_OF_INTEGERS; I_THM;
                                            IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!a:A. a IN ideal_generated (ring_of_integers k) {d}
            ==> a IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(ring_of_integers(k:A ring))` THEN
      SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[ring_of_integers; RING_CARRIER_SUBRING_GENERATED_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!n a:A. a IN ideal_generated (ring_of_integers k) {d}
              ==> &1 / &2 <
                  Re((psi(ring_0(infinite_adele_ring k),
                          finite_adele_map (ring_of_integers k,k) I a):complex)
                     pow (2 EXP n))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL [ASM_SIMP_TAC[EXP; COMPLEX_POW_1]; ALL_TAC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REWRITE_TAC[EXP; GSYM COMPLEX_POW_POW] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_add k a (a:A)`) THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
          `ideal_generated (ring_of_integers k) {d:A}`; `a:A`; `a:A`]
          IN_RING_IDEAL_ADD) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `x = y ==> &1 / &2 < Re(x pow m) ==> &1 / &2 < Re(y pow m)`) THEN
      ASM_SIMP_TAC[COMPLEX_POW_2] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I (a:A)`;
        `ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I (a:A)`]) THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      ASM_SIMP_TAC[RING_0; RING_ADD_LZERO];
      ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC msi_re_pow2 THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[adelic_additive_character; adele_ring; PROD_RING; IN_CROSS;
                 RING_0]) in

  let msi_t_in_k = prove
   (`!(k:A ring) psi t d.
       number_field k /\ adelic_additive_character k psi /\
       t IN ring_carrier(mixed_space_ring k) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi *
                   (sum (real_infinite_places k)
                        (\v. FST t v * FST(mixed_space_map k z) v) +
                    sum (complex_infinite_places k)
                        (\v. &2 * Re(SND t v *
                                     SND(mixed_space_map k z) v)))) *
                     ii)) /\
       d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
       (!a. a IN ideal_generated (ring_of_integers k) {d}
            ==> psi(ring_0(infinite_adele_ring k),
                    finite_adele_map (ring_of_integers k,k) I a) = Cx(&1))
       ==> ?a1. a1 IN ring_carrier k /\
                t = mixed_space_map k (infinite_adele_map k a1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
        (CONJUNCT1(CONJUNCT2 th)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
    SUBGOAL_THEN `!s. cexp(Cx(&2 * pi * s) * ii) = Cx(&1) ==> integer s`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[CEXP_EQ_1; IM_MUL_II; RE_CX] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `s:real = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC PI_POS THEN UNDISCH_TAC `&2 * pi * s = &2 * n * pi` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!p q v. v IN real_infinite_places k
               ==> FST(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   FST p v * FST q v) /\
      (!p q v. v IN complex_infinite_places k
               ==> SND(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   SND p v * SND q v)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                  REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; RESTRICTION] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_CARRIER_SUBRING_GENERATED_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers k) {d:A} SUBSET
      ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [MESON_TAC[RING_IDEAL_IDEAL_GENERATED; ring_ideal]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ideal_generated (ring_of_integers k) {d:A}`]
      MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                     `ideal_generated (ring_of_integers k) {d:A}`]
        RING_IDEAL_IMP_FRACTIONAL_IDEAL) THEN
      ASM_REWRITE_TAC[IMAGE_I; RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `d:A` o REWRITE_RULE[EXTENSION]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC; SING_SUBSET; IN_SING;
                   RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:((A->real)->real)#((A->real)->complex)` o
               REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:A) IN ring_carrier k /\ y IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_adele_map k (y:A) IN ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mixed_space_map k (infinite_adele_map k (y:A)) IN
      ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `psi(infinite_adele_map k (y:A),
          ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `psi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `adele_map k (y:A)`] msi_ac_split) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN
        MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
          RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
        ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[adele_map; FST; SND] THEN
      SUBGOAL_THEN
       `psi(ring_0(infinite_adele_ring k),
            finite_adele_map (ring_of_integers k,k) I (y:A)) = Cx(&1) /\
        psi(infinite_adele_map k y,
            finite_adele_map (ring_of_integers k,k) I y) = Cx(&1)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM adele_map] THEN ASM_SIMP_TAC[];
        MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_mul (mixed_space_ring k) t
         (mixed_space_map k (infinite_adele_map k (y:A)))`]
      MIXED_SPACE_ALGEBRA_TRACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `sum (real_infinite_places k)
          (\v. FST(ring_mul (mixed_space_ring k) t
                 (mixed_space_map k (infinite_adele_map k (y:A)))) v) +
      sum (complex_infinite_places k)
          (\v. &2 * Re(SND(ring_mul (mixed_space_ring k) t
                 (mixed_space_map k (infinite_adele_map k y))) v)) =
      sum (real_infinite_places k)
          (\v. FST t v * FST(mixed_space_map k (infinite_adele_map k y)) v) +
      sum (complex_infinite_places k)
          (\v. &2 * Re(SND t v *
                       SND(mixed_space_map k (infinite_adele_map k y)) v))`
    SUBST1_TAC THENL
     [BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]) in

  let msi_inf_triv = prove
   (`!(k:A ring) psi.
       number_field k /\ adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1))
       ==> !x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
        (CONJUNCT1(CONJUNCT2 th)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
    SUBGOAL_THEN
     `continuous_map (finite_adele_topology(ring_of_integers k),euclidean)
        (\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex)) =
        psi o (\y. ring_0(infinite_adele_ring k),y)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID] THEN
      MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
      SIMP_TAC[topological_ring; CONTINUOUS_MAP_CONST; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(finite_adele_ring(ring_of_integers k))
          ==> psi(ring_0(infinite_adele_ring(k:A ring)),y) = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`euclidean:complex topology`;
        `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex)`;
        `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(&1)`]
       (CONJUNCT2(MATCH_MP
         (ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
           FINITE_ADELE_MAP_DENSE_CONTINUOUS_EQ)
         (CONJ (ASSUME `dedekind_domain(ring_of_integers(k:A ring))`)
               (ASSUME `field_of_fractions (ring_of_integers k,k)
                          (I:A->A)`))))) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN; CONTINUOUS_MAP_CONST;
                      TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `infinite_adele_map k (a:A) IN ring_carrier(infinite_adele_ring k) /\
        finite_adele_map (ring_of_integers k,k) I a IN
        ring_carrier(finite_adele_ring(ring_of_integers k))`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
        MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
          RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
        ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `psi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `adele_map k (a:A)`] msi_ac_split) THEN
      ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS; FST; SND] THEN
      SUBGOAL_THEN
       `psi(infinite_adele_map k (a:A),
            finite_adele_map (ring_of_integers k,k) I a) = Cx(&1) /\
        psi(infinite_adele_map k a,
            ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[GSYM adele_map] THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
        MESON_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `psi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] msi_ac_split) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `FST(x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      ring_carrier(infinite_adele_ring(k:A ring)) /\
      SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `x IN ring_carrier(adele_ring(k:A ring))` THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `SND(x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
    ASM_REWRITE_TAC[]) in

  prove
   (`!(k:A ring) psi.
        number_field k /\
        adelic_additive_character k psi /\
        ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1))
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                !x. x IN ring_carrier(infinite_adele_ring k)
                    ==> psi(ring_mul (infinite_adele_ring k)
                              (FST(adele_map k a)) x,
                            ring_0 (finite_adele_ring (ring_of_integers k))) =
                        cexp(Cx(&2 * pi) * ii *
                             Cx(sum (complex_embeddings k) (\g. Re(x g))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `(!p q v. v IN real_infinite_places k
               ==> FST(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   FST p v * FST q v) /\
      (!p q v. v IN complex_infinite_places k
               ==> SND(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   SND p v * SND q v) /\
      (!v. v IN real_infinite_places k
           ==> FST(ring_0 (mixed_space_ring (k:A ring))) v = &0) /\
      (!v. v IN complex_infinite_places k
           ==> SND(ring_0 (mixed_space_ring (k:A ring))) v = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                  REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; RESTRICTION] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a. a IN ring_carrier k
           ==> infinite_adele_map k (a:A) IN
               ring_carrier(infinite_adele_ring k)) /\
      (!z. z IN ring_carrier(infinite_adele_ring k)
           ==> mixed_space_map k z IN ring_carrier(mixed_space_ring(k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `psi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
     msi_inf_char) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:((A->real)->real)#((A->real)->complex)`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(t = ring_0(mixed_space_ring(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(!x. x IN ring_carrier(adele_ring(k:A ring))
              ==> (psi:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                       complex) x = Cx(&1))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC msi_inf_triv THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SUM_EQ_0; REAL_MUL_LZERO; COMPLEX_MUL_LZERO; RE_CX;
                   REAL_MUL_RZERO; REAL_ADD_LID; CEXP_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `psi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
     msi_fin_triv) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `psi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `t:((A->real)->real)#((A->real)->complex)`; `d:A`] msi_t_in_k) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(a1:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(t = ring_0(mixed_space_ring(k:A ring)))` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                   (ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP);
                  MATCH_MP RING_HOMOMORPHISM_0
                   (ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP)];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv k (a1:A)` THEN
    SUBGOAL_THEN `ring_inv k (a1:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `x:(A->complex)->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[adele_map; FST] THEN
    SUBGOAL_THEN
     `ring_mul (infinite_adele_ring k)
        (infinite_adele_map k (ring_inv k (a1:A))) x IN
      ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `!s1 s2. s1 = s2
              ==> cexp(Cx(&2 * pi * s1) * ii) = cexp(Cx(&2 * pi) * ii * Cx s2)`
    MATCH_MP_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CX_MUL] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:(A->complex)->complex`] msi_tr_sum) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `mixed_space_map k (x:(A->complex)->complex) =
      ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k (a1:A)))
        (mixed_space_map k
          (ring_mul (infinite_adele_ring k)
             (infinite_adele_map k (ring_inv k a1)) x))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
                     (ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP));
                   RING_MUL] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC;
                   GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
                     (ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP));
                   FIELD_MUL_RINV; RING_MUL_LID;
                   MATCH_MP RING_HOMOMORPHISM_1
                     (ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP)];
      ALL_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]);;
