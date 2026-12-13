(* ========================================================================= *)
(* Poisson summation for adelic pure tensors on a number field k.            *)
(* ADELIC_PURE_TENSOR_POISSON_SUMMATION: for a Haar measure m on the adeles  *)
(* of k normalized by m(adelic box of a Z-basis w) = 1, an adelic additive   *)
(* character psi whose infinite part is x |-> e(trace of the mixed embedding *)
(* of x), e(t) = cexp(2 pi i t), and an adelic pure tensor f (a mixed        *)
(* Schwartz function times a Schwartz-Bruhat function of the finite adeles), *)
(* the sums over k of f and of its Fourier transform (integrand              *)
(* psi(-(v * x)) * f v) are both summable and equal.                         *)
(* Proof: the finite factor is a finite sum of indicators of cosets q + dO^; *)
(* for each coset the lattice Poisson summation of FLT/latticepoisson.ml     *)
(* and the codifferent of FLT/adelicdual.ml give the identity, which is      *)
(* then summed. Helpers are local lets: copies of local lets of other files  *)
(* carry their source lines.                                                 *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "FLT/latticepoisson.ml";;
needs "FLT/adelicdual.ml";;
needs "Multivariate/realanalysis_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for adelic pure tensors.                                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_POISSON_SUMMATION =
  (* Local copy of afp_haar, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_ric, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  (* Local copy of afp_pscale, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_rscale, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_vscale, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_nrm, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_tensor, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_cmeas, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_pmeas, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_bdd, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_sbint, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_ccomp, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
  let afp_ccomp = prove
   (`!(top:A topology) (top':B topology) (f:A->B) (p:B->complex).
       continuous_map (top,top') f /\ continuous_map (top',euclidean) p
       ==> continuous_map (top,euclidean) (\x. p(f x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. (p:B->complex)((f:A->B) x)) = p o f` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ASM_MESON_TAC[CONTINUOUS_MAP_COMPOSE]]) in

  (* Local copy of afp_gcont, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_hcont, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_comb, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_dom, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_split, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of afp_split2, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of isc, a local let of ADELIC_FOURIER_PURE_TENSOR in *)
  (* FLT/adelicinversion.ml. *)
  let isc s th = try fst(dest_const(fst(strip_comb(concl th)))) = s
                 with Failure _ -> false in

  let U2C_FT_PURE_TENSOR_HAAR =
    prove
   (`!(k:A ring) m mi nu.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu
       ==> ?c. &0 < c /\
               (!s. s IN measure_sets (prod_measure mi nu) /\
                    s IN measure_sets m
                    ==> measure_value m s =
                        c * measure_value (prod_measure mi nu) s) /\
               !psi g h w.
                 adelic_additive_character k psi /\
                 continuous_map (infinite_adele_topology k,euclidean) g /\
                 measure_integrable mi g /\
                 schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h
                     /\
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
                                 (ring_mul (finite_adele_ring(ring_of_integers
                                     k))
                                    v (SND w))) *
                           h v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL afp_haar) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `second_countable (infinite_adele_topology (k:A ring)) /\
      second_countable (finite_adele_topology (ring_of_integers k)) /\
      topspace(infinite_adele_topology k) = ring_carrier(infinite_adele_ring k)
          /\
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
      ASM_SIMP_TAC[adele_ring; PROD_RING]]) in

  (* Local copy of ADB_BOUND, a local let of *)
  (* ADELIC_BOX_HAAR_MEASURE_NORMALIZED in FLT/adelicpoisson.ml. *)
  let ADB_BOUND = prove
   (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
       z IN infinite_adele_box k w /\ g IN complex_embeddings k
       ==> norm(z g) <=
           sum {i | i < extension_degree (subfield_generated k {},k) I}
               (\i. norm(g(w i)))`,
    REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in

  let U2C_BOX_CONSTANT = prove
   (`!(k:A ring) (w:num->A) m mi nu c.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       (!s. s IN measure_sets (prod_measure mi nu) /\ s IN measure_sets m
            ==> measure_value m s = c * measure_value (prod_measure mi nu) s) /\
       measure_value m (adelic_box k w) = &1
       ==> c * measure_value mi (infinite_adele_box k w) *
           measure_value nu (integral_finite_adeles(ring_of_integers k)) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `adelic_box (k:A ring) w =
                  infinite_adele_box k w CROSS
                  integral_finite_adeles(ring_of_integers k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; adelic_box; IN_ELIM_THM;
                  IN_CROSS; adele_ring; PROD_RING; infinite_adele_box] THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN SMT_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
    SUBGOAL_THEN
     `compact_in (finite_adele_topology(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    ABBREV_TAC
     `R = sum (complex_embeddings (k:A ring))
         (\g. sum {i | i < extension_degree (subfield_generated k {},k)
             I}
                  (\i. norm((g:A->complex)((w:num->A) i))))` THEN
    SUBGOAL_THEN
     `infinite_adele_box (k:A ring) w SUBSET
      {z | z IN ring_carrier(infinite_adele_ring k) /\
           !g. g IN complex_embeddings k ==> norm(z g) <= R}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:(A->complex)->complex` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[infinite_adele_box; IN_ELIM_THM]; ALL_TAC] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                         {},k) I}
            (\i. norm((g:A->complex)((w:num->A) i)))` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[ADB_BOUND]; ALL_TAC] THEN
      EXPAND_TAC "R" THEN
      MP_TAC(ISPECL
       [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
        `\g:A->complex.
           sum {i | i < extension_degree (subfield_generated (k:A ring)
                                            {},k) I}
               (\i. norm(g((w:num->A) i)))`]
        SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                   EMPTY_SUBSET;
                   SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `R:real`] COMPACT_IN_INFINITE_ADELE_BOX) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`mi:((A->complex)->complex)measure_space`;
                   `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                      measure_space`;
                   `infinite_adele_box (k:A ring) w`;
                   `integral_finite_adeles(ring_of_integers (k:A ring))`]
      PROD_MEASURE_RECTANGLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[MEASURE_FINITE_SUBSET; BOREL_IN_INFINITE_ADELE_BOX];
        ASM_SMT_TAC[]];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `infinite_adele_box (k:A ring) w CROSS
      integral_finite_adeles(ring_of_integers k) IN measure_sets m`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:num->A`] BOREL_IN_ADELIC_BOX) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!s. s IN measure_sets (prod_measure mi nu) /\ s IN measure_sets m
          ==> measure_value m s =
              c * measure_value (prod_measure mi nu)
                    (s:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       ->bool)` THEN
    DISCH_THEN(MP_TAC o SPEC
     `infinite_adele_box (k:A ring) w CROSS
      integral_finite_adeles(ring_of_integers k)`) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    UNDISCH_TAC `measure_value m (adelic_box (k:A ring) w) = &1` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in

  (* Local copy of msi_mu_haar, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let msi_mu_haar = prove
   (`!(k:A ring) mi.
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> haar_measure (ring_additive_group(mixed_space_ring k))
                        (mixed_space_topology k)
             (pushforward_measure (mixed_space_map k)
                                  (ring_carrier(mixed_space_ring k)) mi)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(mixed_space_ring (k:A ring)) =
      group_carrier(ring_additive_group(mixed_space_ring k))`
    SUBST1_TAC THENL [REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group(infinite_adele_ring (k:A ring))`;
      `infinite_adele_topology (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_isomorphism (infinite_adele_ring k,mixed_space_ring k)
                       (mixed_space_map (k:A ring))` THEN
    REWRITE_TAC[ring_isomorphism; group_isomorphism; ring_isomorphisms;
                group_isomorphisms] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]) in

  let NFU = prove
   (`!(m:A measure_space) (a:B->A->bool) (k:B->bool).
       FINITE k /\ (!i. i IN k ==> measure_null m (a i))
       ==> measure_null m (UNIONS (IMAGE a k))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; MEASURE_NULL_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_UNION THEN ASM_SIMP_TAC[]) in

  let U2C_NULL_INTER_UNIONS =
    prove
     (`!(m:A measure_space) (a:B->A->bool) (k:B->bool).
         FINITE k /\ (!i. i IN k ==> a i IN measure_finite m) /\
         (!i j. i IN k /\ j IN k /\ ~(i = j) ==> measure_null m (a i INTER a j))
         ==> UNIONS (IMAGE a k) IN measure_finite m /\
             measure_value m (UNIONS (IMAGE a k)) =
             sum k (\i. measure_value m (a i))`,
      GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; MEASURE_FINITE_EMPTY;
                  MEASURE_VALUE_EMPTY; SUM_CLAUSES] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
      DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th))
          THEN
      REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `measure_null (m:A measure_space)
          ((a:B->A->bool) x INTER UNIONS (IMAGE a s))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(a:B->A->bool) x INTER UNIONS (IMAGE a s) =
          UNIONS (IMAGE (\j. a x INTER a j) s)`
        SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC NFU THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `j:B` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_UNION] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [measure_null]) THEN
      ASM_SIMP_TAC[SUM_CLAUSES] THEN REAL_ARITH_TAC) in

  let U2C_SIGMA_FACTS = prove
   (`!(k:A ring).
       number_field k
       ==> ring_homomorphism(k,mixed_space_ring k)
             (\a. mixed_space_map k (infinite_adele_map k a)) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                  mixed_space_map k (infinite_adele_map k x) =
                  mixed_space_map k (infinite_adele_map k y)
                  ==> x = y)`,
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\a. mixed_space_map (k:A ring) (infinite_adele_map k a)) =
        mixed_space_map k o infinite_adele_map k`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring (k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
    DISCH_THEN(X_CHOOSE_THEN
        `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `infinite_adele_map (k:A ring) x IN ring_carrier(infinite_adele_ring k) /\
      infinite_adele_map k y IN ring_carrier(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ASM_MESON_TAC[]]) in

  let U2C_COSET_INDEX = prove
   (`!(k:A ring) (d:A) (e:num->A->bool) (rep:num->A) (N:num).
       number_field k /\
       (!i j. i IN 1..N /\ j IN 1..N /\ e i = e j ==> i = j) /\
       ring_carrier(quotient_ring (ring_of_integers k)
                     (ideal_generated (ring_of_integers k) {d})) =
       IMAGE e (1..N) /\
       (!i. i IN 1..N
            ==> rep i IN ring_carrier(ring_of_integers k) /\
                ring_coset (ring_of_integers k)
                  (ideal_generated (ring_of_integers k) {d}) (rep i) = e i)
       ==> !z. z IN IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
                          (ring_carrier(ring_of_integers k))
               ==> ?!i. i IN 1..N /\
                        ring_add (mixed_space_ring k)
                         (ring_neg (mixed_space_ring k)
                           (mixed_space_map k (infinite_adele_map k (rep i)))) z
                        IN IMAGE (\a. mixed_space_map k (infinite_adele_map k
                            a))
                                 (ideal_generated (ring_of_integers k) {d})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` U2C_SIGMA_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC `J = ideal_generated (ring_of_integers k) {d:A}` THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `(J:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(ring_of_integers(k:A ring))` THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN 1..N
          ==> (ring_add (mixed_space_ring k)
                (ring_neg (mixed_space_ring k)
                  (mixed_space_map k (infinite_adele_map k ((rep:num->A) i))))
                (mixed_space_map k (infinite_adele_map k b))
               IN IMAGE (\a. mixed_space_map k (infinite_adele_map k a)) J <=>
               ring_coset (ring_of_integers k) J b = (e:num->A->bool) i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      SUBGOAL_THEN `((rep:num->A) i) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_COSET_EQ] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
      SUBGOAL_THEN
       `ring_add (mixed_space_ring k)
          (ring_neg (mixed_space_ring k)
            (mixed_space_map k (infinite_adele_map k ((rep:num->A) i))))
          (mixed_space_map k (infinite_adele_map k b)) =
        mixed_space_map k (infinite_adele_map k (ring_sub k b (rep i)))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
        DISCH_THEN(MP_TAC o SPECL [`b:A`; `(rep:num->A) i`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
        CONJ_TAC THENL [MATCH_MP_TAC RING_NEG; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `ring_sub k b ((rep:num->A) i) = c` (fun th ->
          ASM_REWRITE_TAC[th]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_SUB; SUBSET];
        DISCH_TAC THEN EXISTS_TAC `ring_sub k b ((rep:num->A) i)` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_coset (ring_of_integers k) J (b:A) IN IMAGE (e:num->A->bool)
           (1..N)`
      MP_TAC THENL
       [UNDISCH_TAC `ring_carrier (quotient_ring (ring_of_integers k) J) =
                     IMAGE (e:num->A->bool) (1..N)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
          REWRITE_RULE[IN_IMAGE]) THEN
        EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_coset (ring_of_integers k) J (b:A) = (e:num->A->bool) i /\
        ring_coset (ring_of_integers k) J b = e j`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `!i j. i IN 1..N /\ j IN 1..N /\ (e:num->A->bool) i = e j
                         ==> i = j` THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[]]) in

  (* Local copy of AU3C_MIXED_HAAR_FACTS (renamed U2C_MIXED_HAAR_FACTS *)
  (* here), a local let of MIXED_SPACE_LATTICE_POISSON in *)
  (* FLT/latticepoisson.ml. *)
  let U2C_MIXED_HAAR_FACTS = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space).
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu
       ==> measure_carrier mu = ring_carrier (mixed_space_ring (k:A ring)) /\
           (!s. borel_in (mixed_space_topology k) s ==> s IN measure_sets mu) /\
           group_action (ring_additive_group (mixed_space_ring (k:A ring)))
               (measure_carrier mu) (ring_add (mixed_space_ring (k:A ring))) /\
           (!z. z IN group_carrier(ring_additive_group (mixed_space_ring (k:A
               ring)))
                ==> pushforward_measure (ring_add (mixed_space_ring (k:A ring))
                    z) (measure_carrier mu) mu =
                    mu) /\
           left_invariant_measure (ring_additive_group (mixed_space_ring (k:A
               ring))) mu`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; radon_measure; left_invariant_measure] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace(mixed_space_topology (k:A ring)) = ring_carrier
        (mixed_space_ring (k:A ring))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `ring_additive_group (mixed_space_ring (k:A ring))`
        GROUP_ACTION_GROUP_TRANSLATION) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP]) in

  (* Local copy of PCM_REP (renamed U2C_REP here), a local let of *)
  (* FINITE_ADELE_PRINCIPAL_COSET_MEASURE in FLT/adelicpoisson.ml. *)
  let U2C_REP = prove
   (`!(r:A ring) (j:A->bool) (X:A->bool).
       ring_ideal r j /\ X IN ring_carrier(quotient_ring r j)
       ==> (@x. x IN ring_carrier r /\ ring_coset r j x = X) IN ring_carrier r
           /\
           ring_coset r j (@x. x IN ring_carrier r /\ ring_coset r j x = X) =
               X`,
    REPEAT GEN_TAC THEN SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]) in

  let U2C_LATTICE_INDEX_DOMAIN = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space)
       (D:((A->real)->real)#((A->real)->complex)->bool) (d:A).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       fundamental_domain
         (IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
                (ring_carrier(ring_of_integers k)))
         (ring_add(mixed_space_ring k)) mu D /\
       D IN measure_finite mu /\
       d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k)
       ==> ?D'. fundamental_domain
                  (IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
                      a))
                         (ideal_generated (ring_of_integers k) {d}))
                  (ring_add(mixed_space_ring k)) mu D' /\
                D' IN measure_finite mu /\
                measure_value mu D' =
                &(ideal_norm (ring_of_integers k)
                   (ideal_generated (ring_of_integers k) {d})) *
                measure_value mu D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o
      MATCH_MP U2C_MIXED_HAAR_FACTS) THEN
    MP_TAC(SPEC `k:A ring` U2C_SIGMA_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC `J = ideal_generated (ring_of_integers k) {d:A}` THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `(J:A->bool) SUBSET ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (J:A->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN SUBGOAL_THEN `(d:A) IN J` MP_TAC THENL
       [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET];
        ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]];
      ALL_TAC] THEN
    ABBREV_TAC
     `N = CARD(ring_carrier(quotient_ring (ring_of_integers k) (J:A->bool)))`
         THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `rep = \i. @x. x IN ring_carrier(ring_of_integers k) /\
                    ring_coset (ring_of_integers k) J x = (e:num->A->bool) i`
                        THEN
    SUBGOAL_THEN
     `!i. i IN 1..N
          ==> (rep:num->A) i IN ring_carrier(ring_of_integers k) /\
              ring_coset (ring_of_integers k) J (rep i) = (e:num->A->bool) i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN BETA_TAC THEN
      MATCH_MP_TAC U2C_REP THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_carrier (quotient_ring (ring_of_integers k) J) =
                   IMAGE (e:num->A->bool) (1..N)` THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `d:A`; `e:num->A->bool`; `rep:num->A`; `N:num`]
      U2C_COSET_INDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
     `!S. ring_ideal (ring_of_integers k) S
          ==> IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a)) S
              subgroup_of ring_additive_group(mixed_space_ring k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `S:A->bool` THEN REWRITE_TAC[ring_ideal; RING_OF_INTEGERS] THEN
      STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group(k:A ring)` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET_TRANS];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`ring_additive_group(mixed_space_ring(k:A ring))`;
      `ring_add(mixed_space_ring(k:A ring))`;
      `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
      `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
             (ring_carrier(ring_of_integers k))`;
      `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
             (J:A->bool)`;
      `D:((A->real)->real)#((A->real)->complex)->bool`; `1..N`;
      `\i. mixed_space_map (k:A ring) (infinite_adele_map k ((rep:num->A) i))`]
     FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL)) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_CARRIER; IMAGE_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN
        ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THEN
      TRY(X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `(rep:num->A) i` THEN ASM_SIMP_TAC[]);
      ALL_TAC] THEN
  DISCH_TAC THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier(mixed_space_ring k)
          ==> IMAGE (ring_add (mixed_space_ring k) a)
                (D:((A->real)->real)#((A->real)->complex)->bool)
              IN measure_finite mu /\
              measure_value mu (IMAGE (ring_add (mixed_space_ring k) a) D) =
              measure_value mu D`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring(k:A ring))`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `a:((A->real)->real)#((A->real)->complex)`;
        `D:((A->real)->real)#((A->real)->complex)->bool`]
        LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> mixed_space_map (k:A ring) (infinite_adele_map k x) IN
              ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,mixed_space_ring k)
                    (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))`
                        THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..N ==> (rep:num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!x. x IN IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
                     (ring_carrier(ring_of_integers k))
          ==> ring_neg (mixed_space_ring k) x IN
              IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
                    (ring_carrier(ring_of_integers k))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `ring_carrier(ring_of_integers(k:A ring))`) THEN
      REWRITE_TAC[RING_IDEAL_CARRIER; subgroup_of; RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i IN 1..N /\ j IN 1..N /\ ~(i = j)
            ==> measure_null mu
                 (IMAGE (ring_add (mixed_space_ring k)
                   (ring_neg (mixed_space_ring k)
                     (mixed_space_map (k:A ring)
                       (infinite_adele_map k ((rep:num->A) i))))) D INTER
                  IMAGE (ring_add (mixed_space_ring k)
                   (ring_neg (mixed_space_ring k)
                     (mixed_space_map (k:A ring)
                       (infinite_adele_map k ((rep:num->A) j))))) D)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `fundamental_domain
         (IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
                (ring_carrier(ring_of_integers k)))
         (ring_add(mixed_space_ring k)) mu
         (D:((A->real)->real)#((A->real)->complex)->bool)` THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [fundamental_domain]) THEN
      SUBGOAL_THEN
       `!i. i IN 1..N
            ==> mixed_space_map (k:A ring) (infinite_adele_map k ((rep:num->A)
                i))
                IN IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
                    a))
                         (ring_carrier(ring_of_integers k))`
      ASSUME_TAC THENL
       [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(rep:num->A) l` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(rep:num->A) i = rep j` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall (concl th) &&
          can (find_term (fun t -> t = `ring_carrier(k:A ring)`)) (concl th) &&
          can (find_term (fun t -> t = `infinite_adele_map (k:A ring)`))
            (concl th) &&
          is_eq (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
        ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_neg (mixed_space_ring(k:A ring))`)
            THEN
        ASM_SIMP_TAC[RING_NEG_NEG];
        ALL_TAC] THEN
      UNDISCH_TAC `~(i:num = j)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `(e:num->A->bool) i`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
  EXISTS_TAC
     `UNIONS {IMAGE (ring_add (mixed_space_ring k)
                      (ring_neg (mixed_space_ring k)
                        (mixed_space_map (k:A ring)
                          (infinite_adele_map k ((rep:num->A) i)))))
                    (D:((A->real)->real)#((A->real)->complex)->bool) |
              i IN 1..N}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    MP_TAC(ISPECL
     [`mu:(((A->real)->real)#((A->real)->complex))measure_space`;
      `\i. IMAGE (ring_add (mixed_space_ring k)
                   (ring_neg (mixed_space_ring k)
                     (mixed_space_map (k:A ring)
                       (infinite_adele_map k ((rep:num->A) i)))))
                 (D:((A->real)->real)#((A->real)->complex)->bool)`;
      `1..N`] U2C_NULL_INTER_UNIONS) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_neg (mixed_space_ring k)
         (mixed_space_map (k:A ring) (infinite_adele_map k ((rep:num->A) i))) IN
        ring_carrier(mixed_space_ring k)`
      ASSUME_TAC THENL [MATCH_MP_TAC RING_NEG THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `sum (1..N) (\i. measure_value mu
                   (D:((A->real)->real)#((A->real)->complex)->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `ring_neg (mixed_space_ring k)
         (mixed_space_map (k:A ring) (infinite_adele_map k ((rep:num->A) i))) IN
        ring_carrier(mixed_space_ring k)`
      ASSUME_TAC THENL [MATCH_MP_TAC RING_NEG THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]];
      REWRITE_TAC[SUM_CONST_NUMSEG; ideal_norm] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `((N:num) + 1) - 1 = N`]]) in

  let U2C_INF_BOX_FINITE = prove
   (`!(k:A ring) (w:num->A) mi.
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> infinite_adele_box k w IN measure_finite mi`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC
     `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
           !g. g IN complex_embeddings k
               ==> norm((z:(A->complex)->complex) g) <=
                   sum (complex_embeddings k)
                    (\g. sum {i | i < extension_degree
                                      (subfield_generated k {},k) I}
                             (\i. norm((g:A->complex)((w:num->A) i))))}` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BOREL_IN_INFINITE_ADELE_BOX];
      ASM_SIMP_TAC[COMPACT_IN_INFINITE_ADELE_BOX];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(z:(A->complex)->complex) IN infinite_adele_box k w` THEN
      REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                      {},k) I}
          (\i. norm((g:A->complex)((w:num->A) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADB_BOUND THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
        `\g:A->complex.
           sum {i | i < extension_degree (subfield_generated (k:A ring)
                                            {},k) I}
               (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                   EMPTY_SUBSET;
                   SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]) in

  let U2C_IBOX_UNIQUE = prove
   (`!(k:A ring) (w:num->A) u a1 a2.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       u IN ring_carrier(infinite_adele_ring k) /\
       a1 IN ring_carrier(ring_of_integers k) /\
       a2 IN ring_carrier(ring_of_integers k) /\
       ring_add (infinite_adele_ring k) (infinite_adele_map k a1) u IN
       infinite_adele_box k w /\
       ring_add (infinite_adele_ring k) (infinite_adele_map k a2) u IN
       infinite_adele_box k w
       ==> a1 = a2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
      `(u:(A->complex)->complex),
       ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`]
      ADELIC_BOX_UNIQUE_TRANSLATE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ANTS_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier(ring_of_integers k) /\
            ring_add (infinite_adele_ring k) (infinite_adele_map k a) u IN
            infinite_adele_box k w
            ==> a IN ring_carrier k /\
                ring_add (adele_ring k) (adele_map k a)
                  ((u:(A->complex)->complex),
                   ring_0(finite_adele_ring(ring_of_integers k))) IN
                adelic_box k w`
     (fun th -> ASM_MESON_TAC[th]) THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
                    IN_ELIM_THM; FST; SND] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD; RING_0] THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FRACTION_FIELD; IMAGE_I]) in

  let U2C_DO_DOMAIN = prove
   (`!(k:A ring) (w:num->A) mi.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> fundamental_domain
            (IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
                   (ring_carrier(ring_of_integers k)))
            (ring_add(mixed_space_ring k))
            (pushforward_measure (mixed_space_map k)
                                 (ring_carrier(mixed_space_ring k)) mi)
            (IMAGE (mixed_space_map k) (infinite_adele_box k w)) /\
           IMAGE (mixed_space_map k) (infinite_adele_box k w) IN
           measure_finite (pushforward_measure (mixed_space_map k)
                                 (ring_carrier(mixed_space_ring k)) mi) /\
           measure_value (pushforward_measure (mixed_space_map k)
                                 (ring_carrier(mixed_space_ring k)) mi)
             (IMAGE (mixed_space_map k) (infinite_adele_box k w)) =
           measure_value mi (infinite_adele_box k w)`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
        ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(infinite_adele_ring (k:A
         ring)))
                    (infinite_adele_topology k) mi` THEN
      SIMP_TAC[haar_measure; radon_measure;
          TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier(infinite_adele_ring (k:A ring))
                      ==> mixed_space_map k x IN ring_carrier(mixed_space_ring
                          k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
    DISCH_THEN(X_CHOOSE_THEN
        `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `infinite_adele_box (k:A ring) w SUBSET
        ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[infinite_adele_box; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x | x IN ring_carrier(infinite_adele_ring (k:A ring)) /\
                       mixed_space_map (k:A ring) x IN
                       IMAGE (mixed_space_map k) (infinite_adele_box k w)} =
                  infinite_adele_box k w`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                   `ring_carrier(mixed_space_ring (k:A ring))`;
                   `mi:((A->complex)->complex)measure_space`]
                       PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `IMAGE (mixed_space_map (k:A ring)) (infinite_adele_box k w)
        SUBSET
                  ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]; ALL_TAC]) THEN
    (REPEAT CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC U2C_INF_BOX_FINITE THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]) THEN
    (MATCH_MP_TAC FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[BOREL_IN_INFINITE_ADELE_BOX] THEN
    MP_TAC(ISPEC `k:A ring` U2C_SIGMA_FACTS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC) THEN
    (CONJ_TAC THENL [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC]
        THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_sub k (b:A) a` THEN
      CONJ_TAC THENL
       [MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB (CONJUNCT1(MATCH_MP
           U2C_SIGMA_FACTS
          (ASSUME `number_field (k:A ring)`)))) THEN
        DISCH_THEN(MP_TAC o SPECL [`b:A`; `a:A`]) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]);
        MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `b:A`; `a:A`] RING_SUB)
            THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]];
      ALL_TAC]) THEN
    (CONJ_TAC THENL
     [X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x IN
        ring_carrier(infinite_adele_ring (k:A ring)) /\
        mixed_space_map k (G x) = x`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
        `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x`]
        INFINITE_ADELE_BOX_INTEGER_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)
          THEN
      SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      EXISTS_TAC `mixed_space_map k (infinite_adele_map k (ring_neg k (s:A)))`
          THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_neg k (s:A)` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `s:A`] RING_NEG) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_sub (infinite_adele_ring k)
        ((G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x)
        (infinite_adele_map k (s:A))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_sub; RING_NEG] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_NEG];
      ALL_TAC]) THEN
    (REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    X_GEN_TAC `a1:A` THEN DISCH_TAC THEN X_GEN_TAC `a2:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x IN
      ring_carrier(infinite_adele_ring (k:A ring)) /\
      mixed_space_map k (G x) = x`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a IN ring_carrier(ring_of_integers k) /\
            b IN infinite_adele_box k w /\
            ring_add (mixed_space_ring k)
              (mixed_space_map k (infinite_adele_map k a)) x =
            mixed_space_map k b
            ==> ring_add (infinite_adele_ring k) (infinite_adele_map k a)
                  ((G:((A->real)->real)#((A->real)->complex)->(A->complex)
                      ->complex)
                   x) IN infinite_adele_box (k:A ring) w`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `b:(A->complex)->complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `(b:(A->complex)->complex) IN
                    ring_carrier(infinite_adele_ring (k:A ring))` ASSUME_TAC
                        THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `mixed_space_map k (ring_add (infinite_adele_ring k)
          (infinite_adele_map k a)
          ((G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex)
           x)) = mixed_space_map (k:A ring) b`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM
        `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`) THEN
      ASM_SIMP_TAC[RING_ADD];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `a1:A = a2` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC U2C_IBOX_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `w:num->A`;
      `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x`]
          THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[])) in

  (* Local copy of msi_tr_sum, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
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

  (* Local copy of msi_psi_inf, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let msi_psi_inf = prove
   (`!(k:A ring) psi u w.
       number_field k /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                = cexp(Cx(&2 * pi) * ii *
                       Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       u IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> psi(ring_neg (infinite_adele_ring k)
                 (ring_mul (infinite_adele_ring k) u w),
               ring_0 (finite_adele_ring (ring_of_integers k))) =
           cexp(--(Cx(&2 * pi) * ii *
             Cx(sum (real_infinite_places k)
                  (\v. FST (mixed_space_map k u) v *
                       FST (mixed_space_map k w) v) +
                sum (complex_infinite_places k)
                  (\v. &2 * Re(SND (mixed_space_map k u) v *
                               SND (mixed_space_map k w) v)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_neg (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) u w)
      IN ring_carrier(infinite_adele_ring (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg (infinite_adele_ring k)
       (ring_mul (infinite_adele_ring k) u w):(A->complex)->complex`]
       msi_tr_sum) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_RNEG; GSYM CX_NEG] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_NEG_ADD; GSYM SUM_NEG] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    (SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN complex_embeddings
      k`
     ASSUME_TAC THENL
      [ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING;
                     REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
       ALL_TAC] THEN
     REWRITE_TAC[mixed_space_map; INFINITE_ADELE_RING] THEN
     ASM_REWRITE_TAC[RESTRICTION])
    THENL
     [SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN real_embeddings k`
      MP_TAC THENL [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `cnj((u:(A->complex)->complex) (infinite_place_embedding k v)) =
        u(infinite_place_embedding k v) /\
        cnj((w:(A->complex)->complex) (infinite_place_embedding k v)) =
        w(infinite_place_embedding k v)`
      MP_TAC THENL
       [UNDISCH_TAC `u IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
        UNDISCH_TAC `w IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_EQ; cnj; complex_mul; complex_neg; RE; IM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `Im((u:(A->complex)->complex) (infinite_place_embedding k v)) = &0`
      SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REWRITE_TAC[complex_neg; RE] THEN REAL_ARITH_TAC]) in

  (* Local copy of msi_ft_push, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let msi_ft_push = prove
   (`!(k:A ring) psi mi g u.
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                = cexp(Cx(&2 * pi) * ii *
                       Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       u IN ring_carrier(infinite_adele_ring k)
       ==> measure_integral mi
            (\v. psi(ring_neg (infinite_adele_ring k)
                       (ring_mul (infinite_adele_ring k) v u),
                     ring_0 (finite_adele_ring (ring_of_integers k))) *
                 g(mixed_space_map k v)) =
           measure_integral
            (pushforward_measure (mixed_space_map k)
                                 (ring_carrier(mixed_space_ring k)) mi)
            (\z. cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum (real_infinite_places k)
                        (\v. FST z v * FST (mixed_space_map k u) v) +
                      sum (complex_infinite_places k)
                        (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
                 * g z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
      ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(infinite_adele_ring (k:A
       ring)))
                    (infinite_adele_topology k) mi` THEN
      SIMP_TAC[haar_measure; radon_measure;
        TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
      ALL_TAC] THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                   `ring_carrier(mixed_space_ring (k:A ring))`;
                   `mi:((A->complex)->complex)measure_space`; rand(rhs w)]
           MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->real^2) g. (!x. x IN measure_carrier m ==> f x = g x)
            ==> measure_integral m f = measure_integral m g`) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `v:(A->complex)->complex` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC msi_psi_inf THEN
    ASM_REWRITE_TAC[]) in

  (* Local copy of ADH_L198_BOXCPT, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_BOXCPT = prove
   (`!(k:A ring) r.
       compact_in (mixed_space_topology k)
        {y | y IN topspace(mixed_space_topology k) /\
             (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
             (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
           (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
           (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
      cartesian_product (real_infinite_places k) (\v. real_interval[--r,r])
        CROSS
      cartesian_product (complex_infinite_places k) (\w. cball(vec
        0:complex,r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
                  TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                  TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_space_topology; COMPACT_IN_CROSS;
                COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
                REAL_COMPACT_INTERVAL; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]) in

  (* Local copy of ADH_L198_MIXSC, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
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
     (`!k:A ring. number_field k ==> second_countable (mixed_space_topology k)`,
      X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
      SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                    FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                      REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[mixed_space_topology] THEN MATCH_MP_TAC
        SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SCR; SECOND_COUNTABLE_EUCLIDEAN]) in

  (* Local copy of ADH_L198_MIXTOP, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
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
     (`!k:A ring. topological_ring (mixed_space_ring k) (mixed_space_topology
       k)`,
      GEN_TAC THEN REWRITE_TAC[mixed_space_ring; mixed_space_topology] THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
      REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; TRR]) in

  (* Local copy of ADH_L198_RMUL, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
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

  (* Local copy of ADH_L198_SCALE, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_SCALE = prove
   (`!(k:A ring) m r s.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       &0 < r /\ s IN measure_sets m
       ==> IMAGE (ring_mul (mixed_space_ring k)
                   (RESTRICTION (real_infinite_places k) (\v. r),
                    RESTRICTION (complex_infinite_places k) (\v. Cx r))) s IN
                      measure_sets m /\
           measure_value m (IMAGE (ring_mul (mixed_space_ring k)
                   (RESTRICTION (real_infinite_places k) (\v. r),
                    RESTRICTION (complex_infinite_places k) (\v. Cx r))) s) =
           r pow (CARD(real_infinite_places k) + 2 *
             CARD(complex_infinite_places k)) *
           measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `w:((A->real)->real)#((A->real)->complex) =
      (RESTRICTION (real_infinite_places (k:A ring)) (\v. r),
       RESTRICTION (complex_infinite_places k) (\v. Cx r))` THEN
    SUBGOAL_THEN `ring_unit (mixed_space_ring (k:A ring)) w` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[mixed_space_ring; RING_UNIT_PROD_RING;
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
    MP_TAC(ISPECL [`mixed_space_ring (k:A ring)`; `mixed_space_topology (k:A
      ring)`;
                   `w:((A->real)->real)#((A->real)->complex)`] ADH_L198_RMUL)
                     THEN
    ASM_REWRITE_TAC[ADH_L198_MIXTOP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring (k:A ring))`;
                   `mixed_space_topology (k:A ring)`;
                   `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `ring_mul (mixed_space_ring (k:A ring)) w`] HAAR_MODULUS)
                     THEN
    ASM_SIMP_TAC[ADH_L198_MIXSC; HAAR_MODULUS_MIXED_SPACE_MUL] THEN
    DISCH_THEN(MP_TAC o SPEC
      `s:(((A->real)->real)#((A->real)->complex))->bool` o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[FST; SND]
      THEN
    SUBGOAL_THEN
     `product (real_infinite_places (k:A ring))
        (\v. abs(RESTRICTION (real_infinite_places k) (\v. r) v)) =
      product (real_infinite_places k) (\v. r) /\
      product (complex_infinite_places k)
        (\v. norm(RESTRICTION (complex_infinite_places k) (\v. Cx r) v) pow 2) =
      product (complex_infinite_places k) (\v. r pow 2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_REFL; REAL_LT_IMP_LE;
                   REAL_POW2_ABS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_CONST] THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]) in

  (* Local copy of ADH_L198_BOXMEAS, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_BOXMEAS = prove
   (`!(k:A ring) m r.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       &0 < r
       ==> {y | y IN topspace(mixed_space_topology k) /\
                (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}
           IN measure_finite m /\
           measure_value m
            {y | y IN topspace(mixed_space_topology k) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
           r pow (CARD(real_infinite_places k) + 2 *
             CARD(complex_infinite_places k)) *
           measure_value m
            {y | y IN topspace(mixed_space_topology k) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (mixed_space_topology (k:A ring)) m`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. {y | y IN topspace(mixed_space_topology (k:A ring)) /\
               (!v. v IN real_infinite_places k ==> abs(FST y v) <= t) /\
               (!w. w IN complex_infinite_places k ==> norm(SND y w) <= t)}
          IN measure_finite m` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC(prove
       (`!top (m:C measure_space) s.
           radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
        SIMP_TAC[radon_measure])) THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[ADH_L198_BOXCPT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `r:real`; `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`]
       ADH_L198_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring (k:A ring))
        (RESTRICTION (real_infinite_places k) (\v. r),
         RESTRICTION (complex_infinite_places k) (\v. Cx r)) =
      (\y. RESTRICTION (real_infinite_places k) (\v. r * FST y v),
           RESTRICTION (complex_infinite_places k) (\v. Cx r * SND y v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_space_ring; PROD_RING;
                  PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                    PAIR_EQ] THEN
      SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
      EXISTS_PAIR_THM;
                PAIR_EQ; mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                  o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`x:(A->real)->real`; `y:(A->real)->complex`] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`RESTRICTION (real_infinite_places (k:A ring)) (\v. inv(r:real) * x v)`;
        `RESTRICTION (complex_infinite_places (k:A ring)) (\v. Cx(inv r) * y
          v)`] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                   COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                     CX_MUL;
                   REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                   COMPLEX_MUL_LID] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `z:A->real` THEN COND_CASES_TAC THEN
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

  (* Local copy of ADH_L198_GEO, a local let of MIXED_SHAPE_FOURIER_SCHWARTZ *)
  (* in FLT/adelicinversion.ml. *)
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

  (* Local copy of ADH_L198_MEAS, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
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

  (* Local copy of ADH_L198_POW2, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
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

  (* Local copy of ADH_L198_PLACES, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_PLACES = prove
   (`!k:A ring. number_field k
       ==> ~(real_infinite_places k UNION complex_infinite_places k = {})`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_infinite_places] THEN
    SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s UNION (t DIFF s) = t`;
             REAL_COMPLEX_INFINITE_PLACES_SUBSET] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY]) in

  (* Local copy of ADH_L198_SUPF, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_SUPF = prove
   (`!(k:A ring) (y:((A->real)->real)#((A->real)->complex)).
       number_field k
       ==> &0 <= sup({abs(FST y v) | v IN real_infinite_places k} UNION
                     {norm(SND y w) | w IN complex_infinite_places k}) /\
           (!v. v IN real_infinite_places k
                ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                  real_infinite_places k} UNION
                                        {norm(SND y w) | w IN
                                          complex_infinite_places k})) /\
           (!w. w IN complex_infinite_places k
                ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                  real_infinite_places k} UNION
                                         {norm(SND y w) | w IN
                                           complex_infinite_places k}))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
      FINITE(complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[complex_infinite_places] THEN
     ASM_MESON_TAC[FINITE_INFINITE_PLACES; FINITE_SUBSET; FINITE_DIFF;
                   REAL_COMPLEX_INFINITE_PLACES_SUBSET];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE({abs(FST (y:((A->real)->real)#((A->real)->complex)) v) | v IN
       real_infinite_places (k:A ring)} UNION
             {norm(SND y w) | w IN complex_infinite_places k}) /\
      ~({abs(FST y v) | v IN real_infinite_places k} UNION
        {norm(SND y w) | w IN complex_infinite_places k} = {})`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
      MP_TAC(ISPEC `k:A ring` ADH_L198_PLACES) THEN ASM_REWRITE_TAC[] THEN
        SET_TAC[]];
     ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_SUP_FINITE] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MP_TAC(ISPEC `k:A ring` ADH_L198_PLACES) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
    MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]) in

  (* Local copy of ADH_L198_TERM, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
  let ADH_L198_TERM = prove
   (`!(f:num->real) j. (!i. &0 <= f i) /\ real_summable (from 0) f
       ==> f j <= real_infsum (from 0) f`,
    (* Multivariate/realanalysis.ml *)
    ACCEPT_TAC REAL_TERM_LE_INFSUM) in

  (* Local copy of ADH_L198_MIXINT, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let ADH_L198_MIXINT = prove
   (`!(k:A ring) m (G:((A->real)->real)#((A->real)->complex)->complex) n C.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       continuous_map (mixed_space_topology k,euclidean) G /\
       CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
       (!y. y IN topspace(mixed_space_topology k)
            ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                          {norm(SND y w) | w IN complex_infinite_places k}))
                pow n * norm(G y) <= C)
       ==> measure_integrable m G`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
       THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    MP_TAC(GEN `j:num` (ISPECL [`k:A ring`;
      `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                                `(&2:real) pow j`] ADH_L198_BOXMEAS)) THEN
    ASM_REWRITE_TAC[REAL_LT_POW2] THEN
    ABBREV_TAC `d = CARD(real_infinite_places (k:A ring)) + 2 *
      CARD(complex_infinite_places k)` THEN
    ABBREV_TAC `b = measure_value
      (m:(((A->real)->real)#((A->real)->complex))measure_space)
       {y | y IN topspace(mixed_space_topology (k:A ring)) /\
            (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
            (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}` THEN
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
           (\y:((A->real)->real)#((A->real)->complex).
              (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) /\
          measure_real_integral m
           (\y. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places k ==> abs(FST y v) <= &2 pow
                j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) =
          (abs C * &2 pow n * b) * (&2 pow d * inv(&2 pow n)) pow j`
    ASSUME_TAC THENL
    [GEN_TAC THEN
     MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `\y:((A->real)->real)#((A->real)->complex).
          (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2 pow
            j) /\
          (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)`;
       `abs(C:real) * &2 pow n * inv(&2 pow n) pow j`]
         MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     SUBGOAL_THEN `((&2:real) pow j) pow d = (&2 pow d) pow j` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y:((A->real)->real)#((A->real)->complex).
        real_summable (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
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
    MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
      `\j:num (y:((A->real)->real)#((A->real)->complex)).
          (abs C * &2 pow n * inv(&2 pow n) pow j) *
          (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2
            pow j) /\
              (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)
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
      (G:((A->real)->real)#((A->real)->complex)->complex)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC ADH_L198_MEAS THEN EXISTS_TAC `mixed_space_topology (k:A
      ring)` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y. y IN topspace(mixed_space_topology (k:A ring))
          ==> norm((G:((A->real)->real)#((A->real)->complex)->complex) y) <=
              real_infsum (from 0)
               (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                    (if (!v. v IN real_infinite_places k ==> abs(FST y v) <=
                      &2 pow j) /\
                        (!w. w IN complex_infinite_places k ==> norm(SND y w)
                          <= &2 pow j)
                     then &1 else &0))`
    ASSUME_TAC THENL
    [X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
     USE_THEN "dec" (MP_TAC o SPEC `y:((A->real)->real)#((A->real)->complex)`)
       THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(ISPECL [`k:A ring`; `y:((A->real)->real)#((A->real)->complex)`]
       ADH_L198_SUPF) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     ABBREV_TAC `M = sup({abs(FST (y:((A->real)->real)#((A->real)->complex))
       v) |
                          v IN real_infinite_places (k:A ring)} UNION
                         {norm(SND y w) | w IN complex_infinite_places k})` THEN
     STRIP_TAC THEN DISCH_TAC THEN
     MP_TAC(SPEC `M:real` ADH_L198_POW2) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `(abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN real_infinite_places (k:A ring) ==>
                          abs(FST (y:((A->real)->real)#((A->real)->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)` THEN
     CONJ_TAC THENL
     [SUBGOAL_THEN `(!v. v IN real_infinite_places (k:A ring) ==>
                         abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
                           <= &2 pow j) /\
                    (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                      &2 pow j)`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THENL
      [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC ADH_L198_GEO THEN EXISTS_TAC `M:real` THEN
        ASM_REWRITE_TAC[NORM_POS_LE];
      MP_TAC(ISPECL [`\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN real_infinite_places (k:A ring) ==>
                          abs(FST (y:((A->real)->real)#((A->real)->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)`; `j:num`] ADH_L198_TERM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN `measure_real_integrable m
                   (\y.
                     norm((G:((A->real)->real)#((A->real)->complex)->complex)
                       y))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `\y. norm((G:((A->real)->real)#((A->real)->complex)->complex) y)`;
       `\y:((A->real)->real)#((A->real)->complex). real_infsum (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0))`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
     ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `lift o (\y.
       norm((G:((A->real)->real)#((A->real)->complex)->complex) y)) =
                    (lift o (norm:complex->real)) o G` SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[]];
     ALL_TAC] THEN
  (*STEP*)
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `G:((A->real)->real)#((A->real)->complex)->complex`; `i:num`]
           MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `lift o (\x.
      (G:((A->real)->real)#((A->real)->complex)->complex) x$i) =
                  (\v:complex. lift(v$i)) o G` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
      THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[LINEAR_LIFT_COMPONENT]) in

  (* Local copy of AP_LINE_BOUND, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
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

  (* Local copy of AP_MIXED_LINE, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_LINE = prove
   (`!(k:A ring) (d:(((A->real)->real)#((A->real)->complex))list->
                    ((A->real)->real)#((A->real)->complex)->complex) e x b.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       e IN ring_carrier(mixed_space_ring k) /\
       x IN ring_carrier(mixed_space_ring k) /\
       (!z. z IN ring_carrier(mixed_space_ring k) ==> norm(d [e] z) <= b)
       ==> !t. norm(d [] (RESTRICTION (real_infinite_places k)
                            (\v. FST x v + t * FST e v),
                          RESTRICTION (complex_infinite_places k)
                            (\v. SND x v + Cx t * SND e v)) - d [] x)
               <= b * abs t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `P = \t. (RESTRICTION (real_infinite_places k)
                 (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                      t * FST (e:((A->real)->real)#((A->real)->complex)) v),
               RESTRICTION (complex_infinite_places k)
                 (\v. SND x v + Cx t * SND e v))` THEN
    SUBGOAL_THEN `!t. (P:real->((A->real)->real)#((A->real)->complex)) t IN
                      ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:real->((A->real)->real)#((A->real)->complex)) (&0) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_RID; ETA_AX] THEN
      UNDISCH_TAC `(x:((A->real)->real)#((A->real)->complex)) IN
                   ring_carrier(mixed_space_ring k)` THEN
      SPEC_TAC(`x:((A->real)->real)#((A->real)->complex)`,
               `x:((A->real)->real)#((A->real)->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      SIMP_TAC[RESTRICTION_FIXPOINT; IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t0. ((\t. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                        (drop t))) has_vector_derivative
            d [e] (P(drop t0))) (at t0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t0:real^1` THEN
      MP_TAC(ISPECL
       [`\t:real^1. t - t0`;
        `\s:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                           (drop t0 + drop s)):complex`;
        `vec 1:real^1`;
        `(d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) [e]
        ((P:real->((A->real)->real)#((A->real)->complex)) (drop t0)):complex`;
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
         [`[]:(((A->real)->real)#((A->real)->complex))list`;
          `e:((A->real)->real)#((A->real)->complex)`;
          `(P:real->((A->real)->real)#((A->real)->complex))(drop t0)`]) THEN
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
     [`\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                         (drop t)):complex`;
      `\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) [e]
                     ((P:real->((A->real)->real)#((A->real)->complex))
                          (drop t)):complex`; `b:real`] AP_LINE_BOUND) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
    ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[]) in

  (* Local copy of AP_MIXED_STEP, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_STEP = prove
   (`!(k:A ring)
     (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
       real)->complex)->complex)) B w0 w1 v.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                (v IN real_infinite_places k \/ v IN complex_infinite_places k)
                ==> norm(d l x) <= B l v) /\
       w0 IN ring_carrier(mixed_space_ring k) /\ w1 IN
         ring_carrier(mixed_space_ring k) /\
       (v IN real_infinite_places k \/ v IN complex_infinite_places k) /\
       (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
       ==> norm(d [] w1 - d [] w0) <=
           B [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else
             &0),
              RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v * abs(FST
                w1 v - FST w0 v) +
           B [(RESTRICTION (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
                else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
           B [(RESTRICTION (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
                Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `e1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. if u = v then &1 else &0),
              RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))` THEN
    ABBREV_TAC `e2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
                else Cx(&0)))` THEN
    ABBREV_TAC `e3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
                Cx(&0)))` THEN
    ABBREV_TAC `u1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (w0:((A->real)->real)#((A->real)->complex)) u + (FST
          (w1:((A->real)->real)#((A->real)->complex)) v - FST
            (w0:((A->real)->real)#((A->real)->complex)) v) * FST
              (e1:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (w0:((A->real)->real)#((A->real)->complex)) u + Cx(FST
        (w1:((A->real)->real)#((A->real)->complex)) v - FST
          (w0:((A->real)->real)#((A->real)->complex)) v) * SND
            (e1:((A->real)->real)#((A->real)->complex)) u))` THEN
    ABBREV_TAC `u2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (u1:((A->real)->real)#((A->real)->complex)) u + (Re(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
              (e2:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (u1:((A->real)->real)#((A->real)->complex)) u + Cx(Re(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
            (e2:((A->real)->real)#((A->real)->complex)) u))` THEN
    ABBREV_TAC `u3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (u2:((A->real)->real)#((A->real)->complex)) u + (Im(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
              (e3:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (u2:((A->real)->real)#((A->real)->complex)) u + Cx(Im(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
            (e3:((A->real)->real)#((A->real)->complex)) u))` THEN
    SUBGOAL_THEN `(e1:((A->real)->real)#((A->real)->complex)) IN
      ring_carrier(mixed_space_ring k) /\
        (e2:((A->real)->real)#((A->real)->complex)) IN
          ring_carrier(mixed_space_ring k) /\
                  (e3:((A->real)->real)#((A->real)->complex)) IN
                    ring_carrier(mixed_space_ring k) /\
                      (u1:((A->real)->real)#((A->real)->complex)) IN
                        ring_carrier(mixed_space_ring k) /\
                  (u2:((A->real)->real)#((A->real)->complex)) IN
                    ring_carrier(mixed_space_ring k) /\
                      (u3:((A->real)->real)#((A->real)->complex)) IN
                        ring_carrier(mixed_space_ring k)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u3:((A->real)->real)#((A->real)->complex)) = w1`
      SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(w1:((A->real)->real)#((A->real)->complex)) IN
       ring_carrier(mixed_space_ring k)` THEN
      UNDISCH_TAC `!u. ~(u = v) ==> FST
        (w1:((A->real)->real)#((A->real)->complex)) u = FST
          (w0:((A->real)->real)#((A->real)->complex)) u /\
                                    SND w1 u = SND w0 u` THEN
      MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
      SPEC_TAC(`w1:((A->real)->real)#((A->real)->complex)`,`w1:((A->real)->
        real)#((A->real)->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u:A->real = v` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                  IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e1:((A->real)->real)#((A->real)->complex)`;
            `w0:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e1] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
      (w1:((A->real)->real)#((A->real)->complex)) v - FST
        (w0:((A->real)->real)#((A->real)->complex)) v`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e2:((A->real)->real)#((A->real)->complex)`;
            `u1:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e2] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e3:((A->real)->real)#((A->real)->complex)`;
            `u2:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e3] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[NORM_ARITH
     `!a b c x:real^2 w y z.
        norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
        ==> norm(c - x) <= w + y + z`]) in

  (* Local copy of AP_MIXED_COORD_INDUCT, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_COORD_INDUCT = prove
   (`!(k:A ring)
     (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
       real)->complex)->complex))
         (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
      (x1:(A->real)->real) (x2:(A->real)->complex) y1 y2.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                (v IN real_infinite_places k \/ v IN complex_infinite_places k)
                ==> norm(d l x) <= B l v) /\
       x1 IN EXTENSIONAL(real_infinite_places k) /\ x2 IN
         EXTENSIONAL(complex_infinite_places k) /\
       y1 IN EXTENSIONAL(real_infinite_places k) /\ y2 IN
         EXTENSIONAL(complex_infinite_places k)
       ==> !s. FINITE s
               ==> s SUBSET (real_infinite_places k UNION
                 complex_infinite_places k)
               ==> norm(d [] (RESTRICTION (real_infinite_places k) (\u. if u IN
                 s then y1 u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN s then y2 u else
             x2 u)) - d [] (x1,x2)) <=
                   sum s (\v. B [(RESTRICTION (real_infinite_places k) (\u. if u
                     = v then &1 else &0),
                 RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v *
                   abs(y1 v - x1 v) +
               B [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then
                   Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
               B [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                   else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
      ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
       `!s (f:B->C). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
      REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:A->real`; `s:(A->real)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
      `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN
        (s:(A->real)->bool) then (y1:(A->real)->real) u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN
             (s:(A->real)->bool) then (y2:(A->real)->complex) u else x2 u))`;
      `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN (v INSERT
        (s:(A->real)->bool)) then (y1:(A->real)->real) u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN (v INSERT
             (s:(A->real)->bool)) then (y2:(A->real)->complex) u else x2 u))`;
               `v:A->real`] AP_MIXED_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
         REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
          REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_REWRITE_TAC[GSYM IN_UNION];
        X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
      ALL_TAC] THEN
    REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
    SUBGOAL_THEN `(if v IN real_infinite_places k then (y1:(A->real)->real) v
      else ARB) -
                  (if v IN real_infinite_places k then x1 v else ARB) = y1 v -
                    x1 v /\
                  (if v IN complex_infinite_places k then
                    (y2:(A->real)->complex) v else ARB) -
                  (if v IN complex_infinite_places k then x2 v else ARB) = y2 v
                    - x2 v`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SMT_TAC[NORM_ARITH
     `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                         ==> norm(c - a) <= p + q`]) in

  (* Local copy of AP_MIXED_COORD, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_COORD = prove
   (`!(k:A ring) g.
       number_field k /\ mixed_schwartz k g
       ==> ?b1 b2 b3.
             !x y. x IN ring_carrier(mixed_space_ring k) /\ y IN
               ring_carrier(mixed_space_ring k)
                   ==> norm(g y - g x) <=
                       sum (real_infinite_places k UNION complex_infinite_places
                         k)
                        (\v. b1 v * abs(FST y v - FST x v) +
                             b2 v * abs(Re(SND y v - SND x v)) +
                             b3 v * abs(Im(SND y v - SND x v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
      FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_space_ring k) /\
                      (v IN real_infinite_places k \/ v IN
                        complex_infinite_places k)
                      ==>
                        norm((d:((((A->real)->real)#((A->real)->complex))list->
                          ((A->real)->real)#((A->real)->complex)->complex)) l x)
                            <= b`
    MP_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:(((A->real)->real)#((A->real)->complex))list`;
       `v:A->real`] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`l:(((A->real)->real)#((A->real)->complex))list`; `0`; `v:A->real`])
          THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
        `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`)]
          THEN
    MAP_EVERY EXISTS_TAC
     [`\v:A->real.
       (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
         [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else &0),
                   RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v`;
      `\v:A->real.
        (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
          [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then
                     Cx(&1) else Cx(&0)))] v`;
      `\v:A->real.
        (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
          [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                     else Cx(&0)))] v`] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->complex`;
                         `y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
                IN_UNIV] THEN
    DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
               CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
                   `x1:(A->real)->real`; `x2:(A->real)->complex`;
                   `y1:(A->real)->real`; `y2:(A->real)->complex`]
           AP_MIXED_COORD_INDUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `real_infinite_places (k:A ring) UNION complex_infinite_places k`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
    (SUBGOAL_THEN
      `(RESTRICTION (real_infinite_places (k:A ring))
         (\u. if u IN real_infinite_places k UNION complex_infinite_places k
              then (y1:(A->real)->real) u else x1 u),
        RESTRICTION (complex_infinite_places k)
         (\u. if u IN real_infinite_places k UNION complex_infinite_places k
              then (y2:(A->real)->complex) u else x2 u)) = (y1,y2)`
      (fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
     MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
      `!(s:B->bool) (f:B->C) g.
         g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
         ==> RESTRICTION s f = g`) THEN
     ASM_SIMP_TAC[IN_UNION])) in

  (* Local copy of AP_PROJ_CONT, a local let of MIXED_SHAPE_FOURIER_SCHWARTZ *)
  (* in FLT/adelicinversion.ml. *)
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

  (* Local copy of AP_MIXED_CONTINUOUS, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_CONTINUOUS = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ mixed_schwartz k g
       ==> continuous_map (mixed_space_topology k,euclidean) g`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AP_MIXED_COORD) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:(A->real)->real`
     (X_CHOOSE_THEN `b2:(A->real)->real`
      (X_CHOOSE_THEN `b3:(A->real)->real` ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring) UNION complex_infinite_places k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES; FINITE_UNION;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real. continuous_map (mixed_space_topology k,euclideanreal)
         (\y:((A->real)->real)#((A->real)->complex). FST y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). FST y v) =
                    (\z. z v) o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology (real_infinite_places(k:A ring)) (\v. euclideanreal)`
         THEN
      REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
        IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real. continuous_map (mixed_space_topology k,euclidean)
         (\y:((A->real)->real)#((A->real)->complex). SND y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). SND y v) =
                    (\z. z v) o SND` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology (complex_infinite_places(k:A ring))
          (\v. (euclidean:(complex)topology))` THEN
      REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real x:((A->real)->real)#((A->real)->complex).
        continuous_map (mixed_space_topology k,euclideanreal)
          (\y. (SND y v - SND x v)$1) /\
        continuous_map (mixed_space_topology k,euclideanreal)
          (\y. (SND y v - SND x v)$2)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `continuous_map (mixed_space_topology k,euclidean)
         (\y:((A->real)->real)#((A->real)->complex).
            SND y v - SND (x:((A->real)->real)#((A->real)->complex)) v)`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:((A->real)->real)#((A->real)->complex).
        continuous_map (mixed_space_topology k,euclideanreal)
         (\y. sum (real_infinite_places k UNION complex_infinite_places k)
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND x v)) +
                    b3 v * abs(Im(SND y v - SND x v))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
    REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]
      THEN
    X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{y | y IN ring_carrier(mixed_space_ring k) /\
           sum (real_infinite_places k UNION complex_infinite_places k)
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND
                      (x:((A->real)->real)#((A->real)->complex)) v)) +
                    b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:((A->real)->real)#((A->real)->complex)`)
       THEN
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                  TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
      SMT_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
        IM_CX;
                      REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
      REWRITE_TAC[IN_ELIM_THM; dist] THEN
      X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
      ASM_SIMP_TAC[]]) in

  (* Local copy of AP_MIXED_DECAY, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_DECAY = prove
   (`!(k:A ring) g n.
       number_field k /\ mixed_schwartz k g
       ==> ?C. &0 <= C /\
               !x R. x IN ring_carrier(mixed_space_ring k) /\ &0 <= R /\
                     ((?v. v IN real_infinite_places k /\ R <= abs(FST x v)) \/
                      (?v. v IN complex_infinite_places k /\
                           R <= norm(SND x v)))
                     ==> R pow n * norm(g x) <= C`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
     `d:(((A->real)->real)#((A->real)->complex))list->
        ((A->real)->real)#((A->real)->complex)->complex` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`[]:(((A->real)->real)#((A->real)->complex))list`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:(A->real)->real`) THEN
    SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `sum (real_infinite_places (k:A ring) UNION
                     complex_infinite_places k) (\v. abs((b:(A->real)->real)
                       v))` THEN
    ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS; FINITE_UNION] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((b:(A->real)->real) v)` THEN
    (CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`{v:A->real}`;
        `real_infinite_places (k:A ring) UNION complex_infinite_places k`;
        `\v. abs((b:(A->real)->real) v)`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
                   EMPTY_SUBSET;
        IN_UNION]])
    THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(FST (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(SND (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]]]) in

  (* Local copy of AP_POW_DECAY_ARITH, a local let of *)
  (* MIXED_SHAPE_FOURIER_SCHWARTZ in FLT/adelicinversion.ml. *)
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

  (* Local copy of AP_MIXED_SUP_DECAY, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let AP_MIXED_SUP_DECAY = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex) n.
       number_field k /\ mixed_schwartz k g
       ==> ?C. !y. y IN topspace(mixed_space_topology k)
                   ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                     UNION
                                 {norm(SND y w) | w IN complex_infinite_places
                                   k}))
                       pow n * norm(g y) <= C`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    ASM_CASES_TAC
     `real_infinite_places(k:A ring) = {} /\ complex_infinite_places k = {}`
       THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNION_EMPTY] THEN
      EXISTS_TAC `(&1 + sup {}) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex)
                         ((\v:A->real. ARB:real),(\v:A->real. ARB:complex)))`
                           THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
      ASM_REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                      cartesian_product; IN_ELIM_THM; NOT_IN_EMPTY;
                      REWRITE_RULE[IN] IN_EXTENSIONAL;
                      REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `y1 = (\v:A->real. ARB:real) /\ y2 = (\v:A->real.
        ARB:complex)`
       (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring)) /\ FINITE(complex_infinite_places
       k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`; `0`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d0"))) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`; `n:num`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d1"))) THEN
    EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `{abs(FST (y:((A->real)->real)#((A->real)->complex)) v) |
                   v IN real_infinite_places (k:A ring)} UNION
                  {norm(SND y w) | w IN complex_infinite_places k}` SUP_FINITE)
                    THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                   IMAGE_EQ_EMPTY];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC AP_POW_DECAY_ARITH THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
     [(USE_THEN "d0" (MP_TAC o SPECL
        [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL]);
      (USE_THEN "d0" (MP_TAC o SPECL
        [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL])]) in

  (* Local copy of MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
   (`!(k:A ring) mu g.
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
                  (mixed_space_topology k) mu /\
     mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g /\
         measure_integrable mu g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[AP_MIXED_CONTINUOUS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `g:((A->real)->real)#((A->real)->complex)->complex`;
                   `CARD(real_infinite_places(k:A ring)) + 2 *
                     CARD(complex_infinite_places k) + 1`]
                       AP_MIXED_SUP_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MATCH_MP_TAC ADH_L198_MIXINT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `CARD(real_infinite_places(k:A ring)) + 2
      * CARD(complex_infinite_places k) + 1`; `C:real`] THEN
    ASM_SIMP_TAC[AP_MIXED_CONTINUOUS] THEN ARITH_TAC) in

  (* Local copy of msi_ms_comp, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let msi_ms_comp = prove
   (`!(k:A ring) mi (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       mixed_schwartz k g
       ==> continuous_map (infinite_adele_topology k,euclidean)
                          (\u. g(mixed_space_map k u)) /\
           measure_integrable mi (\u. g(mixed_space_map k u))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\u. (g:((A->real)->real)#((A->real)->complex)->complex)
                         (mixed_space_map k u)) = g o mixed_space_map k`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `pushforward_measure (mixed_space_map (k:A ring))
                      (ring_carrier(mixed_space_ring k)) mi`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`]
           MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    ASM_SIMP_TAC[msi_mu_haar] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
      ASM_MESON_TAC[CONTINUOUS_MAP_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
      ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(infinite_adele_ring (k:A
       ring)))
                    (infinite_adele_topology k) mi` THEN
      SIMP_TAC[haar_measure; radon_measure;
        TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                   `ring_carrier(mixed_space_ring (k:A ring))`;
                   `mi:((A->complex)->complex)measure_space`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`]
           MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]) in

  let U2C_FT_PUSH = prove
   (`!(k:A ring) psi mi g u.
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                = cexp(Cx(&2 * pi) * ii *
                       Cx(algebra_trace(real_ring,mixed_space_ring k)
                          (\a. RESTRICTION (real_infinite_places k) (\v. a),
                               RESTRICTION (complex_infinite_places k)
                                           (\v. Cx a))
                          (mixed_space_map k z)))) /\
       u IN ring_carrier(infinite_adele_ring k)
       ==> measure_integral mi
            (\v. psi(ring_neg (infinite_adele_ring k)
                       (ring_mul (infinite_adele_ring k) v u),
                     ring_0 (finite_adele_ring (ring_of_integers k))) *
                 g(mixed_space_map k v)) =
           measure_integral
            (pushforward_measure (mixed_space_map k)
                                 (ring_carrier(mixed_space_ring k)) mi)
            (\z. cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum (real_infinite_places k)
                        (\v. FST z v * FST (mixed_space_map k u) v) +
                      sum (complex_infinite_places k)
                        (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
                 * g z)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC msi_ft_push THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[msi_tr_sum] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex` o CONJUNCT1) THEN
    ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE]) in

  (* Local copy of the theorem USUM_SUPERSET of FLT/mf_eisnh.ml. *)
  let USUM_SUPERSET = prove
   (`!s t f:A->real^N.
          t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
          ==> family_sum s f = family_sum t f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN ASM_REWRITE_TAC[]) in

  (* Local copy of the theorem USUM_EQ of FLT/mf_eisnh.ml. *)
  let USUM_EQ = prove
   (`!s f g:A->real^N. (!x. x IN s ==> f x = g x) ==> family_sum s f =
    family_sum s g`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    ASM_MESON_TAC[]) in

  (* Local copy of the theorem USUMMABLE_EQ_ON of FLT/mf_tatetransfer.ml. *)
  let USUMMABLE_EQ_ON = prove
   (`!s f g:A->complex.
          family_summable s f /\ (!x. x IN s ==> f x = g x)
              ==> family_summable s g`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum t (\x. norm((f:A->complex) x))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_MESON_TAC[SUBSET]) in

  let U2C_USUM_SUPPORT_REINDEX =
    prove
   (`!(s:A->bool) (t:B->bool) (e:B->A) (G:A->complex) (H:B->complex)
      (P:A->bool).
       (!x. x IN s ==> (P x <=> ?a. a IN t /\ x = e a)) /\
       (!a. a IN t ==> e a IN s /\ G(e a) = H a) /\
       (!a b. a IN t /\ b IN t /\ e a = e b ==> a = b)
       ==> (family_summable s (\x. G x * (if P x then Cx(&1) else Cx(&0))) <=>
            family_summable t H) /\
           family_sum s (\x. G x * (if P x then Cx(&1) else Cx(&0))) =
               family_sum t H`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `FF = \x:A. (G:A->complex) x * (if P x then Cx(&1) else Cx(&0))` THEN
    SUBGOAL_THEN `IMAGE (e:B->A) t SUBSET s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN s /\ ~(x IN IMAGE (e:B->A) t) ==> (FF:A->complex) x = vec 0`
    ASSUME_TAC THENL
     [EXPAND_TAC "FF" THEN BETA_TAC THEN REWRITE_TAC[IN_IMAGE; COMPLEX_VEC_0]
         THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:B. a IN t ==> ((FF:A->complex) o (e:B->A)) a = H a`
    ASSUME_TAC THENL
     [EXPAND_TAC "FF" THEN REWRITE_TAC[o_THM] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(P:A->bool)(e(a:B))`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A->bool`; `IMAGE (e:B->A) t`; `FF:A->complex`]
      USUM_SUPERSET) THEN
    MP_TAC(ISPECL [`s:A->bool`; `IMAGE (e:B->A) t`; `FF:A->complex`]
      FAMILY_SUMMABLE_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_REINDEX th;
                                        MATCH_MP FAMILY_SUMMABLE_REINDEX th])
                                        THEN
    CONJ_TAC THENL
     [EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC USUMMABLE_EQ_ON THENL
       [EXISTS_TAC `(FF:A->complex) o (e:B->A)`;
        EXISTS_TAC `H:B->complex`] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC USUM_EQ THEN ASM_REWRITE_TAC[]]) in

  let U2C_COSET_LHS = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex) (d:A)
      (q:A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\
       ~(d = ring_0(ring_of_integers k)) /\ q IN ring_carrier k
       ==> (family_summable (ring_carrier k)
             (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                  (if finite_adele_map (ring_of_integers k,k) I a IN
                      IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                          k))
                                  (finite_adele_map (ring_of_integers k,k) I q)
                                  (ring_mul (finite_adele_ring
                                              (ring_of_integers k))
                                    (finite_adele_map (ring_of_integers k,k) I
                                        d)
                                    z))
                            (integral_finite_adeles (ring_of_integers k))
                   then Cx(&1) else Cx(&0))) <=>
            family_summable (ideal_generated (ring_of_integers k) {d})
             (\a. g(ring_add (mixed_space_ring k)
                     (mixed_space_map k (infinite_adele_map k q))
                     (mixed_space_map k (infinite_adele_map k a))))) /\
           family_sum (ring_carrier k)
             (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                  (if finite_adele_map (ring_of_integers k,k) I a IN
                      IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                          k))
                                  (finite_adele_map (ring_of_integers k,k) I q)
                                  (ring_mul (finite_adele_ring
                                              (ring_of_integers k))
                                    (finite_adele_map (ring_of_integers k,k) I
                                        d)
                                    z))
                            (integral_finite_adeles (ring_of_integers k))
                   then Cx(&1) else Cx(&0))) =
           family_sum (ideal_generated (ring_of_integers k) {d})
             (\a. g(ring_add (mixed_space_ring k)
                     (mixed_space_map k (infinite_adele_map k q))
                     (mixed_space_map k (infinite_adele_map k a))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `q:A`; `d:A`] FINITE_ADELE_MAP_IN_INTEGRAL_COSET) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ideal_generated (ring_of_integers k) {d} <=>
            ?a. a IN ring_carrier(ring_of_integers k) /\ x = ring_mul k d a`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides;
                   RING_OF_INTEGERS] THEN
      GEN_TAC THEN EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `d:A`; `a:A`] RING_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:A. a IN ideal_generated (ring_of_integers k) {d}
            ==> a IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    MATCH_MP_TAC U2C_USUM_SUPPORT_REINDEX THEN
    EXISTS_TAC `\a:A. ring_add k q a` THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[RING_ADD]; ALL_TAC] THEN
      AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `q:A`; `a:A`; `b:A`] RING_ADD_LCANCEL) THEN
      ASM_SIMP_TAC[]]) in

  let U2C_COSET_FINITE_FT = prove
   (`!(k:A ring)
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool)->complex)
      (nu:(((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
      (d:A) (q:A) (xi:A).
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       d IN ring_carrier(ring_of_integers k) /\ q IN ring_carrier k /\
       xi IN ring_carrier k
       ==> measure_integral nu
            (\v. psi(ring_0 (infinite_adele_ring k),
                     ring_neg (finite_adele_ring(ring_of_integers k))
                       (ring_mul (finite_adele_ring(ring_of_integers k)) v
                          (finite_adele_map (ring_of_integers k,k) I xi))) *
                 (if v IN IMAGE (\z. ring_add
                           (finite_adele_ring(ring_of_integers k))
                           (finite_adele_map (ring_of_integers k,k) I q)
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I d) z))
                          (integral_finite_adeles(ring_of_integers k))
                  then Cx(&1) else Cx(&0))) =
           psi(ring_0 (infinite_adele_ring k),
               ring_neg (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                    (finite_adele_map (ring_of_integers k,k) I q)
                    (finite_adele_map (ring_of_integers k,k) I xi))) *
           Cx(measure_value nu
               (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                            (finite_adele_map (ring_of_integers k,k) I q)
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                               (finite_adele_map (ring_of_integers k,k) I d) z))
                      (integral_finite_adeles(ring_of_integers k)))) *
           (if ring_mul k d xi IN
               number_field_codifferent (subfield_generated k {},k) I
            then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> finite_adele_map (ring_of_integers k,k) I x IN
                ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `nu:(((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `\v:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
         (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->complex)
         (ring_0(infinite_adele_ring k),v)`;
      `q:A`; `d:A`; `finite_adele_map (ring_of_integers k,k) I (xi:A)`]
     FINITE_ADELE_FOURIER_INDICATOR_PRINCIPAL_COSET) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [adelic_additive_character]) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(ring_0(infinite_adele_ring (k:A ring)),
          x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `(ring_0(infinite_adele_ring (k:A ring)),
          y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
      ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring(ring_of_integers k))
        (finite_adele_map (ring_of_integers k,k) I d)
        (finite_adele_map (ring_of_integers k,k) I xi) =
      finite_adele_map (ring_of_integers k,k) I (ring_mul k d (xi:A))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->complex`;
      `ring_mul k d (xi:A)`] ADELIC_CHARACTER_FINITE_PART_CODIFFERENT) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in

  (* Local copy of IAM_L50_TRACE_MUL, a local let of *)
  (* MIXED_SPACE_LATTICE_POISSON in FLT/latticepoisson.ml. *)
  let IAM_L50_TRACE_MUL = prove
   (`!(k:A ring) p q.
       number_field k /\
       p IN ring_carrier(mixed_space_ring k) /\
       q IN ring_carrier(mixed_space_ring k)
       ==> algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places k) (\v. Cx a))
            (ring_mul (mixed_space_ring k) p q) =
           sum (real_infinite_places k) (\v. FST p v * FST q v) +
           sum (complex_infinite_places k)
               (\v. &2 * Re(SND p v * SND q v))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`q:((A->real)->real)#((A->real)->complex)`;
      `p:((A->real)->real)#((A->real)->complex)`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING] THEN
    REPEAT GEN_TAC THEN BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[RESTRICTION; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]) in

  let U2C_COSET_CHAR = prove
   (`!(k:A ring)
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool)->complex)
      (q:A) (xi:A).
       number_field k /\ adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       q IN ring_carrier k /\ xi IN ring_carrier k
       ==> psi(ring_0 (infinite_adele_ring k),
               ring_neg (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                    (finite_adele_map (ring_of_integers k,k) I q)
                    (finite_adele_map (ring_of_integers k,k) I xi))) =
           cexp(Cx(&2 * pi) * ii *
                Cx(sum (real_infinite_places k)
                     (\v. FST (mixed_space_map k (infinite_adele_map k q)) v *
                          FST (mixed_space_map k (infinite_adele_map k xi)) v) +
                   sum (complex_infinite_places k)
                     (\v. &2 *
                          Re(SND (mixed_space_map k (infinite_adele_map k q)) v
                              *
                             SND (mixed_space_map k (infinite_adele_map k xi))
                                 v))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring(ring_of_integers k))
        (finite_adele_map (ring_of_integers k,k) I q)
        (finite_adele_map (ring_of_integers k,k) I xi) =
      finite_adele_map (ring_of_integers k,k) I (ring_mul k q (xi:A)) /\
      mixed_space_map k (infinite_adele_map k (ring_mul k q xi)) =
      ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k q))
        (mixed_space_map k (infinite_adele_map k xi))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `y = ring_mul k q (xi:A)` THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (y:A) IN
      ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      infinite_adele_map k y IN ring_carrier(infinite_adele_ring k) /\
      mixed_space_map k (infinite_adele_map k q) IN
      ring_carrier(mixed_space_ring k) /\
      mixed_space_map k (infinite_adele_map k xi) IN
      ring_carrier(mixed_space_ring k)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism] o
          check (fun th -> can (term_match []
              `ring_homomorphism(k,finite_adele_ring
            (ring_of_integers (k:A ring))) f`) (concl th)));
        MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]);
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism] o
          check (fun th -> can (term_match []
              `ring_homomorphism(k,mixed_space_ring
            (k:A ring)) f`) (concl th)));
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism] o
          check (fun th -> can (term_match []
              `ring_homomorphism(k,mixed_space_ring
            (k:A ring)) f`) (concl th)))] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [adelic_additive_character]) THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k)
        (infinite_adele_map k (y:A),
         ring_0(finite_adele_ring(ring_of_integers k)))
        (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y) = adele_map k y /\
      ring_add (adele_ring k)
        (ring_0(infinite_adele_ring k),
         ring_neg (finite_adele_ring(ring_of_integers k))
           (finite_adele_map (ring_of_integers k,k) I y))
        (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y) = ring_0(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING; adele_map; PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_ADD_LNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (ring_add (adele_ring k)
        (infinite_adele_map k (y:A),
         ring_0(finite_adele_ring(ring_of_integers k)))
        (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y)) =
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (infinite_adele_map k (y:A),
         ring_0(finite_adele_ring(ring_of_integers k))) *
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y) /\
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (ring_add (adele_ring k)
        (ring_0(infinite_adele_ring k),
         ring_neg (finite_adele_ring(ring_of_integers k))
           (finite_adele_map (ring_of_integers k,k) I y))
        (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y)) =
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (ring_0(infinite_adele_ring k),
         ring_neg (finite_adele_ring(ring_of_integers k))
           (finite_adele_map (ring_of_integers k,k) I y)) *
      (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->complex) (ring_0(infinite_adele_ring k),
         finite_adele_map (ring_of_integers k,k) I y)`
    MP_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[IAM_L50_TRACE_MUL] THEN STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `!a b c:complex. Cx(&1) = b * c /\ Cx(&1) = a * c ==> a = b`) THEN
    EXISTS_TAC `(psi:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (ring_0(infinite_adele_ring k),
                  finite_adele_map (ring_of_integers k,k) I (y:A))` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in

  let U2C_DUAL_CODIFF = prove
   (`!(k:A ring) (d:A) (x:A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\
       x IN ring_carrier k
       ==> ((!y. y IN ideal_generated (ring_of_integers k) {d}
                 ==> ?n. algebra_trace (subfield_generated k {},k) I
                           (ring_mul k x y) = ring_of_int k n) <=>
            ring_mul k d x IN
            number_field_codifferent (subfield_generated k {},k) I)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN ring_carrier(ring_of_integers k)
            ==> ring_mul k d y IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `d:A`; `y:A`] RING_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN ring_carrier(ring_of_integers k)
            ==> ring_mul k x (ring_mul k d y) = ring_mul k (ring_mul k d x) y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[RING_MUL_ASSOC; RING_MUL_SYM; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; number_field_codifferent; IN_ELIM_THM;
                 RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_UNIV; ring_divides;
                 RING_OF_INTEGERS; RING_MUL] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k d y:A`) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN X_GEN_TAC `y:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[]]) in

  let U2C_PRINCIPAL_FRACTIONAL = prove
   (`!(k:A ring) (d:A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\
       ~(d = ring_0 k)
       ==> fractional_ideal (ring_of_integers k,k) I
             (ideal_generated (ring_of_integers k) {d})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `ideal_generated (ring_of_integers k) {d:A}`]
           RING_IDEAL_IMP_FRACTIONAL_IDEAL) THEN
    REWRITE_TAC[IMAGE_I; RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC]
        THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `{d:A}`; `d:A`]
           IDEAL_GENERATED_INC) THEN
    ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET;
                    RING_OF_INTEGERS] THEN
    ASM SET_TAC[]) in

  (* Local copy of AFF, a local let of FINITE_ADELE_FOURIER_INVERSION in *)
  (* FLT/adelicpoisson.ml. *)
  let AFF = prove
   (`!(r:B ring) top a b.
       topological_ring r top /\ a IN ring_carrier r /\ b IN ring_carrier r
       ==> continuous_map (top,top) (\x. ring_add r a (ring_mul r b x))`,
    REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. ring_add r a (ring_mul r b x)) =
                  (\z. ring_add r (FST z) (SND z)) o
                  (\x. (a:B),ring_mul r b x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:B topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST] THEN
    SUBGOAL_THEN `(\x. ring_mul r b x) =
                  (\z. ring_mul r (FST z) (SND z)) o (\x. (b:B),x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:B topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
                    CONTINUOUS_MAP_ID]) in

  (* Local copy of AP_COSET_CLOPEN, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let AP_COSET_CLOPEN = prove
   (`!(k:A ring) q d.
     number_field k /\
     q IN ring_carrier k /\ d IN ring_carrier k /\ ~(d = ring_0 k)
     ==> open_in (finite_adele_topology(ring_of_integers(k:A ring))) (IMAGE
         (\z. ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
             (finite_adele_map (ring_of_integers k,k) I q)
                  (ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                      (finite_adele_map (ring_of_integers k,k) I d) z))
                          (integral_finite_adeles(ring_of_integers(k:A ring))))
                              /\
         closed_in (finite_adele_topology(ring_of_integers(k:A ring))) (IMAGE
             (\z. ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
                 (finite_adele_map (ring_of_integers k,k) I q)
                  (ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                      (finite_adele_map (ring_of_integers k,k) I d) z))
                          (integral_finite_adeles(ring_of_integers(k:A ring))))
                              /\
         compact_in (finite_adele_topology(ring_of_integers(k:A ring))) (IMAGE
             (\z. ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
                 (finite_adele_map (ring_of_integers k,k) I q)
                  (ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                      (finite_adele_map (ring_of_integers k,k) I d) z))
                          (integral_finite_adeles(ring_of_integers
                              (k:A ring))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(integral_finite_adeles(ring_of_integers(k:A ring))) SUBSET
      ring_carrier (finite_adele_ring(ring_of_integers(k:A ring)))` ASSUME_TAC
          THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (d:A) IN ring_carrier k /\
    ring_mul k d (ring_inv k d) = ring_1 k /\
    ring_mul k (ring_inv k d) d = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_MUL_RINV; FIELD_MUL_LINV; RING_INV;
                  NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `dd = finite_adele_map (ring_of_integers k,k) I (d:A)` THEN
  ABBREV_TAC
   `ee = finite_adele_map (ring_of_integers k,k) I (ring_inv k (d:A))` THEN
  ABBREV_TAC `qq = finite_adele_map (ring_of_integers k,k) I (q:A)` THEN
  SUBGOAL_THEN
   `dd IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring))) /\
    ee IN ring_carrier (finite_adele_ring(ring_of_integers(k:A ring))) /\ qq IN
        ring_carrier (finite_adele_ring(ring_of_integers(k:A ring))) /\
    ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) dd ee = ring_1
        (finite_adele_ring(ring_of_integers(k:A ring))) /\ ring_mul
            (finite_adele_ring(ring_of_integers(k:A ring))) ee dd = ring_1
                (finite_adele_ring(ring_of_integers(k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dd"; "ee"; "qq"] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `topological_ring
      (finite_adele_ring(ring_of_integers(k:A ring)))
          (finite_adele_topology(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `topspace (finite_adele_topology(ring_of_integers(k:A ring))) =
      ring_carrier (finite_adele_ring(ring_of_integers(k:A ring)))` ASSUME_TAC
          THENL
   [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (finite_adele_topology(ring_of_integers(k:A ring)))
      (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers(k:A ring))) qq
          (ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) dd z))
              (integral_finite_adeles(ring_of_integers(k:A ring))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `(finite_adele_topology(ring_of_integers(k:A ring)))` THEN
    ASM_SIMP_TAC[COMPACT_IN_INTEGRAL_FINITE_ADELES;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    MATCH_MP_TAC AFF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers(k:A ring))) qq
       (ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) dd z))
           (integral_finite_adeles(ring_of_integers(k:A ring))) =
    {x | x IN topspace (finite_adele_topology(ring_of_integers(k:A ring))) /\
         (\x. ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
             (ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) ee
                 (ring_neg (finite_adele_ring(ring_of_integers(k:A ring))) qq))
                     (ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                         ee x)) x IN
                             (integral_finite_adeles(ring_of_integers
                              (k:A ring)))}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN EQ_TAC
        THENL
     [DISCH_THEN(X_CHOOSE_THEN
         `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` (CONJUNCTS_THEN2
             SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
          ring_carrier (finite_adele_ring(ring_of_integers(k:A ring)))`
              ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers(k:A ring)))`;
          `ee:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
              `dd:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                  `qq:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       (RING_RULE
       `!r (a:B) b c z. a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ z IN ring_carrier r /\ ring_mul r a b = ring_1
              r
          ==> ring_add r (ring_mul r a (ring_neg r c))
                (ring_mul r a (ring_add r c (ring_mul r b z))) = z`)) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN
      EXISTS_TAC `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
          (ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) ee
              (ring_neg (finite_adele_ring(ring_of_integers(k:A ring))) qq))
                  (ring_mul (finite_adele_ring(ring_of_integers(k:A ring))) ee
                      x)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers(k:A ring)))`;
          `ee:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
              `dd:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                  `qq:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                      `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       (RING_RULE
       `!r (a:B) b c x. a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ x IN ring_carrier r /\ ring_mul r b a = ring_1
              r
          ==> x = ring_add r c (ring_mul r b
                    (ring_add r (ring_mul r a (ring_neg r c)) (ring_mul r a
                        x)))`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
       ((finite_adele_topology(ring_of_integers(k:A ring))),
           (finite_adele_topology(ring_of_integers(k:A ring))))
     (\x. ring_add (finite_adele_ring(ring_of_integers(k:A ring))) (ring_mul
         (finite_adele_ring(ring_of_integers(k:A ring))) ee (ring_neg
             (finite_adele_ring(ring_of_integers(k:A ring))) qq)) (ring_mul
                 (finite_adele_ring(ring_of_integers(k:A ring))) ee x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC AFF THEN ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE;
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE] THEN
  EXISTS_TAC `(finite_adele_topology(ring_of_integers(k:A ring)))` THEN
  ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES;
      CLOSED_IN_INTEGRAL_FINITE_ADELES]) in

  let U2C_COSET_SB = prove
   (`!(k:A ring) (q:A) (d:A).
       number_field k /\ q IN ring_carrier k /\ d IN ring_carrier k /\
       ~(d = ring_0 k)
       ==> schwartz_bruhat (finite_adele_topology(ring_of_integers k))
            (\v. if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers
                k))
                       (finite_adele_map (ring_of_integers k,k) I q)
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d) z))
                       (integral_finite_adeles(ring_of_integers k))
                 then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `q:A`; `d:A`] AP_COSET_CLOPEN) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `S = IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I q)
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d) z))
                       (integral_finite_adeles(ring_of_integers (k:A ring)))`
                           THEN
    ABBREV_TAC `top = finite_adele_topology(ring_of_integers(k:A ring))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(S:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
                  SUBSET topspace top` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:complex->bool` THEN
      SUBGOAL_THEN
       `{x | (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN topspace
           (top:((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology) /\ (if
           x IN S then Cx(&1) else Cx(&0)) IN s} =
        (if Cx(&1) IN s then S else {}) UNION
        (if Cx(&0) IN s then topspace top DIFF S else {})`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN GEN_TAC THEN
        REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_DIFF] THEN
        ASM SET_TAC[];
        MATCH_MP_TAC OPEN_IN_UNION THEN CONJ_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_EMPTY; OPEN_IN_DIFF; OPEN_IN_TOPSPACE]];
      SUBGOAL_THEN
       `{x | (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN topspace
           (top:((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology) /\
             ~((if x IN S then Cx(&1) else Cx(&0)) = Cx(&0))} = S`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        ASM SET_TAC[];
        ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN]]]) in

  let U2C_ADELE_MAP_IN = prove
   (`!(k:A ring) (x:A).
       number_field k /\ x IN ring_carrier k
       ==> infinite_adele_map k x IN ring_carrier(infinite_adele_ring k) /\
           finite_adele_map (ring_of_integers k,k) I x IN
           ring_carrier(finite_adele_ring(ring_of_integers k)) /\
           adele_map k x IN ring_carrier(adele_ring k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS]) in

  let U2C_FT_COSET = prove
   (`!(k:A ring) m mi nu psi
      (g:((A->real)->real)#((A->real)->complex)->complex) (d:A).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       mixed_schwartz k g /\ d IN ring_carrier(ring_of_integers k) /\
       ~(d = ring_0 k)
       ==> ?c. &0 < c /\
               (!s. s IN measure_sets(prod_measure mi nu) /\ s IN measure_sets m
                    ==> measure_value m s = c * measure_value(prod_measure mi
                        nu) s) /\
               !q xi. q IN ring_carrier k /\ xi IN ring_carrier k
                 ==> measure_integral m
                      (\v. psi(ring_neg (adele_ring k)
                                (ring_mul (adele_ring k) v (adele_map k xi))) *
                           (g(mixed_space_map k (FST v)) *
                            (if SND v IN
                                IMAGE (\z. ring_add
                                    (finite_adele_ring(ring_of_integers k))
                                       (finite_adele_map (ring_of_integers k,k)
                                           I q)
                                       (ring_mul
                                           (finite_adele_ring(ring_of_integers
                                           k))
                                         (finite_adele_map (ring_of_integers
                                             k,k) I d) z))
                                      (integral_finite_adeles(ring_of_integers
                                          k))
                             then Cx(&1) else Cx(&0)))) =
                     Cx(c * measure_value nu
                             (IMAGE (\z. ring_add
                                 (finite_adele_ring(ring_of_integers k))
                                       (finite_adele_map (ring_of_integers k,k)
                                           I q)
                                       (ring_mul
                                           (finite_adele_ring(ring_of_integers
                                           k))
                                         (finite_adele_map (ring_of_integers
                                             k,k) I d) z))
                                    (integral_finite_adeles(ring_of_integers
                                        k)))) *
                     (measure_integral
                       (pushforward_measure (mixed_space_map k)
                          (ring_carrier(mixed_space_ring k)) mi)
                       (\z. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST z v *
                                        FST(mixed_space_map k
                                            (infinite_adele_map k xi)) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND z v *
                                        SND(mixed_space_map k
                                            (infinite_adele_map k xi)) v))))) *
                            g z) *
                      cexp(Cx(&2 * pi) * ii *
                           Cx(sum (real_infinite_places k)
                                (\v. FST(mixed_space_map k (infinite_adele_map k
                                    q)) v *
                                     FST(mixed_space_map k (infinite_adele_map k
                                         xi)) v) +
                              sum (complex_infinite_places k)
                                (\v. &2 * Re(SND(mixed_space_map k
                                    (infinite_adele_map k q)) v *
                                     SND(mixed_space_map k (infinite_adele_map k
                                         xi)) v))))) *
                     (if ring_mul k d xi IN
                         number_field_codifferent (subfield_generated k {},k) I
                      then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))measure_space`;
                  `mi:((A->real^2)->real^2)measure_space`;
                      `nu:((A->bool)->(num->A->bool)#(num->A->bool)
                      ->bool)measure_space`]
           U2C_FT_PURE_TENSOR_HAAR) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`q:A`; `xi:A`] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `xi:A`] U2C_ADELE_MAP_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex`;
      `\u. (g:((A->real)->real)#((A->real)->complex)->complex) (mixed_space_map
          k u)`;
      `\v. if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I q)
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d) z))
                       (integral_finite_adeles(ring_of_integers (k:A ring)))
           then Cx(&1) else Cx(&0)`;
      `adele_map k (xi:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[msi_ms_comp; U2C_COSET_SB] THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:((A->real^2)->real^2)measure_space`;
        `g:((A->real)->real)#((A->real)->complex)->complex`] msi_ms_comp) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[adele_map] THEN
    ASM_SIMP_TAC[U2C_FT_PUSH; U2C_COSET_FINITE_FT; U2C_COSET_CHAR] THEN
    SUBGOAL_THEN
     `!(a:complex) b e n i. a * b * e * n * i = (a * n) * (b * e) * i`
     (fun th -> REWRITE_TAC[th; CX_MUL]) THEN CONV_TAC COMPLEX_RING) in

  (* Local copy of the theorem USUM_COMPLEX_LMUL of FLT/mf_poincare.ml. *)
  let USUM_COMPLEX_LMUL = prove
   (`!s f:A->complex c. family_summable s f ==> family_sum s (\x. c * f x) =
    c * family_sum s f`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]) in

  let USUMMABLE_COMPLEX_LMUL = prove
   (`!s f:A->complex c. family_summable s f
    ==> family_summable s (\x. c * f x)`,
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_MUL; SUM_LMUL] THEN
    REPEAT STRIP_TAC
        THEN
    EXISTS_TAC `norm(c:complex) * B` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]) in

  let U2C_COSET_POISSON = prove
   (`!(k:A ring) (w:num->A) m mi nu psi
      (g:((A->real)->real)#((A->real)->complex)->complex) (d:A) (q:A).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       measure_value m (adelic_box k w) = &1 /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure
           (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       mixed_schwartz k g /\ d IN ring_carrier(ring_of_integers k) /\
       ~(d = ring_0 k) /\
       q IN ring_carrier k
       ==> family_summable (ring_carrier k)
             (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                (if finite_adele_map (ring_of_integers k,k) I a IN
                    IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I q)
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                  (integral_finite_adeles(ring_of_integers k))
                 then Cx(&1) else Cx(&0))) /\
           family_summable (ring_carrier k)
             (\xi. measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v (adele_map k xi))) *
                      (g(mixed_space_map k (FST v)) *
                       (if SND v IN
                           IMAGE (\z. ring_add
                               (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I q)
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                  (integral_finite_adeles(ring_of_integers k))
                        then Cx(&1) else Cx(&0))))) /\
           family_sum (ring_carrier k)
             (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                (if finite_adele_map (ring_of_integers k,k) I a IN
                    IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I q)
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                  (integral_finite_adeles(ring_of_integers k))
                 then Cx(&1) else Cx(&0))) =
           family_sum (ring_carrier k)
             (\xi. measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v (adele_map k xi))) *
                      (g(mixed_space_map k (FST v)) *
                       (if SND v IN
                           IMAGE (\z. ring_add
                               (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I q)
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                  (integral_finite_adeles(ring_of_integers k))
                        then Cx(&1) else Cx(&0)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))measure_space`; `mi:((A->real^2)->real^2)measure_space`;
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)->complex`;
                  `g:((A->real)->real)#((A->real)->complex)->complex`; `d:A`]
                      U2C_FT_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)
        THEN
    MP_TAC(SPECL [`k:A ring`; `w:num->A`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))measure_space`; `mi:((A->real^2)->real^2)measure_space`;
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `c:real`]
           U2C_BOX_CONSTANT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `mi:((A->real^2)->real^2)measure_space`]
        msi_mu_haar) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `w:num->A`;
        `mi:((A->real^2)->real^2)measure_space`] U2C_DO_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `pushforward_measure (mixed_space_map k)
        (ring_carrier(mixed_space_ring k))
        (mi:((A->real^2)->real^2)measure_space)`;
       `IMAGE (mixed_space_map k) (infinite_adele_box k (w:num->A))`; `d:A`]
       U2C_LATTICE_INDEX_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:((A->real)->real)#((A->real)->complex)->bool`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `mixed_space_map k (infinite_adele_map k (q:A)) IN
                  ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
     [MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[U2C_ADELE_MAP_IN]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `pushforward_measure (mixed_space_map k)
        (ring_carrier(mixed_space_ring k))
        (mi:((A->real^2)->real^2)measure_space)`;
        `g:((A->real)->real)#((A->real)->complex)->complex`;
       `ideal_generated (ring_of_integers k) {d:A}`;
       `D:((A->real)->real)#((A->real)->complex)->bool`;
       `mixed_space_map k (infinite_adele_map k (q:A))`]
       MIXED_SPACE_LATTICE_POISSON) THEN
    ASM_SIMP_TAC[U2C_PRINCIPAL_FRACTIONAL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`;
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `d:A`; `q:A`]
       FINITE_ADELE_PRINCIPAL_COSET_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`;
        `g:((A->real)->real)#((A->real)->complex)->complex`; `d:A`; `q:A`]
        U2C_COSET_LHS) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])
        THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV o
        RAND_CONV)
      [COMPLEX_MUL_ASSOC]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP USUM_EQ th]) THEN
    MP_TAC(ISPECL [`ring_carrier k:A->bool`;
      `{x:A | x IN ring_carrier (k:A ring) /\ (!y:A. y IN ideal_generated
          (ring_of_integers k) {d:A}
        ==> ?n. algebra_trace (subfield_generated k {},k) I (ring_mul k
            x y) = ring_of_int k n)}`; `\x:A. x`;
      `\x:A. Cx(c * measure_value nu
                             (IMAGE (\z. ring_add
                                 (finite_adele_ring(ring_of_integers k))
                                       (finite_adele_map (ring_of_integers k,k)
                                           I q)
                                       (ring_mul
                                           (finite_adele_ring(ring_of_integers
                                           k))
                                         (finite_adele_map (ring_of_integers
                                             k,k) I d) z))
                                    (integral_finite_adeles(ring_of_integers
                                        k)))) *
    (measure_integral
                       (pushforward_measure (mixed_space_map k)
                          (ring_carrier(mixed_space_ring k)) mi)
                       (\z. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST z v *
                                        FST(mixed_space_map k
                                            (infinite_adele_map k x)) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND z v *
                                        SND(mixed_space_map k
                                            (infinite_adele_map k x)) v))))) *
                            g z) *
                      cexp(Cx(&2 * pi) * ii *
                           Cx(sum (real_infinite_places k)
                                (\v. FST(mixed_space_map k (infinite_adele_map k
                                    q)) v *
                                     FST(mixed_space_map k (infinite_adele_map k
                                         x)) v) +
                              sum (complex_infinite_places k)
                                (\v. &2 * Re(SND(mixed_space_map k
                                    (infinite_adele_map k q)) v *
                                     SND(mixed_space_map k (infinite_adele_map k
                                         x)) v)))))`; `\x:A. Cx(c *
                                         measure_value nu
                             (IMAGE (\z. ring_add
                                 (finite_adele_ring(ring_of_integers k))
                                       (finite_adele_map (ring_of_integers k,k)
                                           I q)
                                       (ring_mul
                                           (finite_adele_ring(ring_of_integers
                                           k))
                                         (finite_adele_map (ring_of_integers
                                             k,k) I d) z))
                                    (integral_finite_adeles(ring_of_integers
                                        k)))) *
    (measure_integral
                       (pushforward_measure (mixed_space_map k)
                          (ring_carrier(mixed_space_ring k)) mi)
                       (\z. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST z v *
                                        FST(mixed_space_map k
                                            (infinite_adele_map k x)) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND z v *
                                        SND(mixed_space_map k
                                            (infinite_adele_map k x)) v))))) *
                            g z) *
                      cexp(Cx(&2 * pi) * ii *
                           Cx(sum (real_infinite_places k)
                                (\v. FST(mixed_space_map k (infinite_adele_map k
                                    q)) v *
                                     FST(mixed_space_map k (infinite_adele_map k
                                         x)) v) +
                              sum (complex_infinite_places k)
                                (\v. &2 * Re(SND(mixed_space_map k
                                    (infinite_adele_map k q)) v *
                                     SND(mixed_space_map k (infinite_adele_map k
                                         x)) v)))))`;
      `\x:A. ring_mul k d x IN number_field_codifferent (subfield_generated k
          {},k) I`] U2C_USUM_SUPPORT_REINDEX) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`k:A ring`; `d:A`; `x:A`] U2C_DUAL_CODIFF) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[];
        SIMP_TAC[IN_ELIM_THM];
        MESON_TAC[]];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[USUM_COMPLEX_LMUL; USUMMABLE_COMPLEX_LMUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_EQ_ON THEN
      FIRST_ASSUM(fun th -> let tm = concl th in
        if is_iff tm then EXISTS_TAC (rand(lhand tm)) else failwith "no") THEN
      ASM_SIMP_TAC[USUMMABLE_COMPLEX_LMUL]; ALL_TAC] THEN
    BINOP_TAC THENL [AP_TERM_TAC; REFL_TAC] THEN
    MATCH_MP_TAC(REAL_FIELD `!x m. &0 < m /\ x * m = &1 ==> inv m = x`) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhs(concl th)) = `:real`))) THEN
    CONV_TAC REAL_RING) in

  (* Local copy of AP_I_MEAS, a local let of FINITE_ADELE_FOURIER_INVERSION *)
  (* in FLT/adelicpoisson.ml. *)
  let AP_I_MEAS = prove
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

  (* Local copy of AP_I_BDD, a local let of FINITE_ADELE_FOURIER_INVERSION *)
  (* in FLT/adelicpoisson.ml. *)
  let AP_I_BDD = prove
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

  (* Local copy of AP_INTEGRABLE_CLOPEN_CASES, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml.  *)
  let AP_INTEGRABLE_CLOPEN_CASES = prove
   (`!(top:B topology) m (f:B->complex) s.
       radon_measure top m /\ continuous_map (top,euclidean) f /\
       open_in top s /\ closed_in top s /\ compact_in top s
       ==> measure_integrable m (\x. if x IN s then f x else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `top frontier_of (s:B->bool) = {}` ASSUME_TAC THENL
     [ASM_MESON_TAC[FRONTIER_OF_EQ_EMPTY; OPEN_IN_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (top,euclidean)
        (\x. if x IN s then (f:B->complex) x else Cx(&0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CASES THEN
      ASM_REWRITE_TAC[SET_RULE `!s:B->bool. {x | x IN s} = s`; NOT_IN_EMPTY;
                      CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      ASM_MESON_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:B topology`; `euclidean:complex topology`;
                   `f:B->complex`; `s:B->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    MATCH_MP_TAC AP_I_BDD THEN
    MAP_EVERY EXISTS_TAC [`s:B->bool`; `B:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AP_I_MEAS THEN EXISTS_TAC `top:B topology` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0]]) in

  let U2C_FIN_COSET_INTEGRABLE = prove
   (`!(k:A ring)
      (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool)->complex)
      (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
      (d:A) (q:A)
      (w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)).
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       adelic_additive_character k psi /\
       q IN ring_carrier k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
       w IN ring_carrier(adele_ring k)
       ==> measure_integrable nu
            (\v. psi(ring_0 (infinite_adele_ring k),
                     ring_neg (finite_adele_ring(ring_of_integers k))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          v (SND w))) *
                 (if v IN IMAGE (\z. ring_add
                           (finite_adele_ring(ring_of_integers k))
                           (finite_adele_map (ring_of_integers k,k) I q)
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I d) z))
                          (integral_finite_adeles(ring_of_integers k))
                  then Cx(&1) else Cx(&0)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `d:A`] AP_COSET_CLOPEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `d:A`] U2C_COSET_SB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool)->complex`;
      `\v. if v IN IMAGE (\z. ring_add
           (finite_adele_ring(ring_of_integers k))
           (finite_adele_map (ring_of_integers k,k) I q)
           (ring_mul (finite_adele_ring(ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I d) z))
          (integral_finite_adeles(ring_of_integers(k:A ring)))
           then Cx(&1) else Cx(&0)`;
               `w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
               ->bool)
         ->bool)`] afp_hcont) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    W(fun (_,gl) -> MP_TAC(ISPECL
     [`finite_adele_topology(ring_of_integers(k:A ring))`;
         `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
         rand gl;
      `IMAGE (\z. ring_add
           (finite_adele_ring(ring_of_integers k))
           (finite_adele_map (ring_of_integers k,k) I q)
           (ring_mul (finite_adele_ring(ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I d) z))
          (integral_finite_adeles(ring_of_integers(k:A ring)))`]
              AP_INTEGRABLE_CLOPEN_CASES)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
     `v:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]) in

  let U2C_USUM_VSUM = prove
   (`!(t:B->bool) (s:C->bool) (ff:C->B->complex).
       FINITE s /\ (!q. q IN s ==> family_summable t (ff q))
       ==> family_summable t (\a. vsum s (\q. ff q a)) /\
           family_sum t (\a. vsum s (\q. ff q a)) =
               vsum s (\q. family_sum t (ff q))`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `!f g:B->complex. family_summable t f /\ family_summable t g
                       ==> family_summable t (\a. f a + g a)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B1:real`)
                                 (X_CHOOSE_TAC `B2:real`)) THEN
      EXISTS_TAC `B1 + B2:real` THEN X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum u (\a:B. norm((f:B->complex) a) + norm((g:B->complex) a))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[NORM_TRIANGLE];
        ASM_SIMP_TAC[SUM_ADD] THEN ASM_MESON_TAC[REAL_LE_ADD2]];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_0; SUM_0] THEN
        MESON_TAC[REAL_LE_REFL];
        MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
        REWRITE_TAC[family_sums; VSUM_0; DIST_REFL] THEN
        MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `s:C->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `ff:C->B->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ff:C->B->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`(ff:C->B->complex) x`; `\a:B. vsum s (\q:C. (ff:C->B->complex) q a)`])
      THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
          REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[USUMS_USUM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[USUMS_USUM]]) in

  let mieq = prove
   (`!m (f:B->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in

  let U2C_FT_EXPAND =
    prove
   (`!(k:A ring)
       (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))measure_space) (mi:((A->real^2)->real^2)measure_space)
       (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
      (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)->complex)
      (g:((A->real)->real)#((A->real)->complex)->complex)
          (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          ->complex) (d:A) (s:A->bool) (c:A->complex) (xi:A).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) nu /\
       adelic_additive_character k psi /\ mixed_schwartz k g /\
       schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h /\
       (!x. x IN ring_carrier(adele_ring k)
            ==> f x = g(mixed_space_map k (FST x)) * h(SND x)) /\
       d IN ring_carrier k /\ ~(d = ring_0 k) /\
       FINITE s /\ s SUBSET ring_carrier k /\
       (!x. x IN ring_carrier(finite_adele_ring(ring_of_integers k))
            ==> h x = vsum s (\q. c q * (if x IN IMAGE (\z. ring_add
                (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))) /\
       xi IN ring_carrier k
       ==> measure_integral m (\v. psi(ring_neg (adele_ring k) (ring_mul
           (adele_ring k) v (adele_map k xi))) * f v) =
           vsum s (\q. c q * measure_integral m
         (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v (adele_map
             k xi))) *
              (g(mixed_space_map k (FST v)) *
               (if SND v IN IMAGE (\z. ring_add
                   (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `xi:A`] U2C_ADELE_MAP_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier
         (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))measure_space) = ring_carrier(adele_ring k) /\
      measure_carrier
          (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space) =
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))measure_space`; `mi:((A->real^2)->real^2)measure_space`;
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`]
      U2C_FT_PURE_TENSOR_HAAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cc:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ft")))) THEN
    SUBGOAL_THEN
     `measure_integral
         (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))measure_space) (\v.
         (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex)(ring_neg (adele_ring k) (ring_mul (adele_ring k) v
         (adele_map (k:A ring) (xi:A)))) * f v) =
      measure_integral
          (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))measure_space) (\v.
          (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)->complex)(ring_neg (adele_ring k) (ring_mul (adele_ring k) v
          (adele_map (k:A ring) (xi:A)))) *
        g(mixed_space_map k (FST v)) * h(SND v))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC mieq THEN X_GEN_TAC
         `v:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    USE_THEN "ft" (MP_TAC o SPECL
     [`psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex`; `\u.
         (g:((A->real)->real)#((A->real)->complex)->complex) (mixed_space_map k
         u)`;
      `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `adele_map
          (k:A ring) (xi:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[msi_ms_comp] THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:((A->real^2)->real^2)measure_space`;
          `g:((A->real)->real)#((A->real)->complex)->complex`] msi_ms_comp) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!q. q IN s ==> measure_integrable
         (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space) (\v.
         (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex)(ring_0 (infinite_adele_ring k),
            ring_neg (finite_adele_ring(ring_of_integers k))
             (ring_mul (finite_adele_ring(ring_of_integers k)) v (SND(adele_map
                 (k:A ring) (xi:A))))) *
          (if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC U2C_FIN_COSET_INTEGRABLE THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral
         (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space) (\v.
         (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex)(ring_0 (infinite_adele_ring k),
            ring_neg (finite_adele_ring(ring_of_integers k))
             (ring_mul (finite_adele_ring(ring_of_integers k)) v (SND(adele_map
                 (k:A ring) (xi:A))))) * h v) =
      vsum (s:A->bool) (\q. (c:A->complex) q * measure_integral
          (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
          (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)->complex)(ring_0 (infinite_adele_ring k),
            ring_neg (finite_adele_ring(ring_of_integers k))
             (ring_mul (finite_adele_ring(ring_of_integers k)) v (SND(adele_map
                 (k:A ring) (xi:A))))) *
          (if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `measure_integral
          (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
          (\v. vsum (s:A->bool) (\q. (c:A->complex) q *
          ((psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)->complex)(ring_0 (infinite_adele_ring k),
            ring_neg (finite_adele_ring(ring_of_integers k))
             (ring_mul (finite_adele_ring(ring_of_integers k)) v (SND(adele_map
                 (k:A ring) (xi:A))))) *
          (if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC mieq THEN X_GEN_TAC
           `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `q:A` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
          [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `\q:A. \v:((A->bool)->(num->A->bool)#(num->A->bool)->bool).
            (c:A->complex) q *
            ((psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool)->complex)(ring_0 (infinite_adele_ring k),
            ring_neg (finite_adele_ring(ring_of_integers k))
             (ring_mul (finite_adele_ring(ring_of_integers k)) v (SND(adele_map
                 (k:A ring) (xi:A))))) *
          (if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))`; `s:A->bool`] MEASURE_INTEGRAL_VSUM)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `q:A` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `q:A` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "ft" (MP_TAC o SPECL
     [`psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex`; `\u.
         (g:((A->real)->real)#((A->real)->complex)->complex) (mixed_space_map k
         u)`;
      `\v:((A->bool)->(num->A->bool)#(num->A->bool)->bool). (if v IN IMAGE (\z.
          ring_add (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))`; `adele_map (k:A ring) (xi:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[msi_ms_comp; U2C_COSET_SB] THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:((A->real^2)->real^2)measure_space`;
          `g:((A->real)->real)#((A->real)->complex)->complex`] msi_ms_comp) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING) in

  prove
   (`!(k:A ring) (w:num->A)
       (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))measure_space)
      (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)->complex)
      (f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          ->complex).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       measure_value m (adelic_box k w) = &1 /\
       adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       adelic_pure_tensor k f
       ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
           family_summable (ring_carrier k)
            (\a. measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) * f v))
                             /\
           family_sum (ring_carrier k) (\a. f(adele_map k a)) =
           family_sum (ring_carrier k)
            (\a. measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) * f v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:((A->real)->real)#((A->real)->complex)->complex`
      (X_CHOOSE_THEN
          `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
          STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `s:A->bool`
      (X_CHOOSE_THEN `c:A->complex` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(X_CHOOSE_TAC `mi:((A->real^2)->real^2)measure_space`) THEN
    MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`) THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
        THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
         REWRITE_TAC[I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k /\ ~(d = ring_0(k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
        `m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))measure_space`; `mi:((A->real^2)->real^2)measure_space`;
        `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `(psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)->complex)`;
          `g:((A->real)->real)#((A->real)->complex)->complex`; `d:A`]
          U2C_COSET_POISSON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "l07") THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier k
            ==> (f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)->complex)(adele_map k a) =
                vsum (s:A->bool) (\q. (c:A->complex) q *
                    (g:((A->real)->real)#((A->real)->complex)
                    ->complex)(mixed_space_map k (infinite_adele_map k a)) *
        (if finite_adele_map (ring_of_integers k,k) I a IN IMAGE (\z. ring_add
            (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))`
    (LABEL_TAC "fa") THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `a:A`] U2C_ADELE_MAP_IN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[adele_map; FST; SND] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `q:A` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!xi:A. xi IN ring_carrier k
             ==> measure_integral
                 (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
                 ->bool)->bool))measure_space)
                  (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A
                      ->bool)#(num->A->bool)->bool)->complex)(ring_neg
                      (adele_ring k) (ring_mul (adele_ring k) v (adele_map (k:A
                      ring) xi))) *
                       (f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num
                           ->A->bool)->bool)->complex) v) =
                 vsum (s:A->bool) (\q. (c:A->complex) q * measure_integral
                     (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num
                     ->A->bool)->bool))measure_space)
         (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
             ->bool)->bool)->complex)(ring_neg (adele_ring k) (ring_mul
             (adele_ring k) v (adele_map (k:A ring) xi))) *
              (g(mixed_space_map k (FST v)) *
               (if SND v IN IMAGE (\z. ring_add
                   (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))))`
    (LABEL_TAC "fx") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC U2C_FT_EXPAND THEN
      MAP_EVERY EXISTS_TAC [`mi:((A->real^2)->real^2)measure_space`;
          `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
          `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`ring_carrier(k:A ring)`; `s:A->bool`;
      `\q:A. \a:A. (c:A->complex) q *
          (g:((A->real)->real)#((A->real)->complex)->complex)(mixed_space_map k
          (infinite_adele_map k a)) *
        (if finite_adele_map (ring_of_integers k,k) I a IN IMAGE (\z. ring_add
            (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))`] U2C_USUM_VSUM)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN
      USE_THEN "l07" (MP_TAC o SPEC `q:A`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`ring_carrier(k:A ring)`; `s:A->bool`;
      `\q:A. \xi:A. (c:A->complex) q * measure_integral
          (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))measure_space)
         (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
             ->bool)->bool)->complex)(ring_neg (adele_ring k) (ring_mul
             (adele_ring k) v (adele_map (k:A ring) xi))) *
              (g(mixed_space_map k (FST v)) *
               (if SND v IN IMAGE (\z. ring_add
                   (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))))`] U2C_USUM_VSUM)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN
      USE_THEN "l07" (MP_TAC o SPEC `q:A`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]; ALL_TAC] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_EQ_ON THEN
      EXISTS_TAC `\a:A. vsum (s:A->bool) (\q. (c:A->complex) q *
          (g:((A->real)->real)#((A->real)->complex)->complex)(mixed_space_map k
          (infinite_adele_map k a)) *
        (if finite_adele_map (ring_of_integers k,k) I a IN IMAGE (\z. ring_add
            (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC USUMMABLE_EQ_ON THEN
      EXISTS_TAC `\xi:A. vsum (s:A->bool) (\q. (c:A->complex) q *
          measure_integral
          (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))measure_space)
         (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
             ->bool)->bool)->complex)(ring_neg (adele_ring k) (ring_mul
             (adele_ring k) v (adele_map (k:A ring) xi))) *
              (g(mixed_space_map k (FST v)) *
               (if SND v IN IMAGE (\z. ring_add
                   (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0)))))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `family_sum (ring_carrier(k:A ring))
      (\a:A. vsum (s:A->bool) (\q. (c:A->complex) q *
          (g:((A->real)->real)#((A->real)->complex)->complex)(mixed_space_map k
          (infinite_adele_map k a)) *
        (if finite_adele_map (ring_of_integers k,k) I a IN IMAGE (\z. ring_add
            (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `family_sum (ring_carrier(k:A ring))
      (\xi:A. vsum (s:A->bool) (\q. (c:A->complex) q * measure_integral
          (m:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))measure_space)
         (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A
             ->bool)->bool)->complex)(ring_neg (adele_ring k) (ring_mul
             (adele_ring k) v (adele_map (k:A ring) xi))) *
              (g(mixed_space_map k (FST v)) *
               (if SND v IN IMAGE (\z. ring_add
                   (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I q)
             (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I d) z))
            (integral_finite_adeles(ring_of_integers k))
          then Cx(&1) else Cx(&0))))))` THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `q:A` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "l07" (MP_TAC o SPEC `q:A`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[USUM_COMPLEX_LMUL]);;
