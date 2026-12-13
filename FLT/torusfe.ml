(* ========================================================================= *)
(* Negation symmetry of the torus fold integral and holomorphy of parametric *)
(* measure integrals. On the product measure pi_measure n m of a             *)
(* negation-invariant measure m on the reals the reflection x -> --x         *)
(* preserves the measure; the fold domain of a lattice and its reflection    *)
(* give the same integral for lattice-invariant integrands, so a fold        *)
(* integral splits at L = 0 into integrals over the high half. A parametric  *)
(* integral over a measure space is holomorphic under a local integrable     *)
(* bound (Cauchy estimates for the difference quotients). Over the positive  *)
(* half of the fold domain the Laplace transform of the fold integral is the *)
(* measure of the cylinder section divided by z * d: first for real z by     *)
(* Tonelli and a shear, then for complex z with positive real part by        *)
(* analytic continuation. Helpers with one top-level user are local lets of  *)
(* that user.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/mf_theta.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/cauchy.ml";;

(* ------------------------------------------------------------------------- *)
(* Integrals over a restricted measure as integrals of the zero extension.   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) g <=>
             measure_integrable m (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m e) g =
            measure_integral m (\x. if x IN e then g x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT; MEASURE_REAL_INTEGRAL_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy of parametric integrals over a measure space.                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_DOMINATED = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     measure_measurable m f /\ measure_real_integrable m g /\
     (!x. x IN measure_carrier m ==> norm(f x) <= g x)
     ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lift o (\x. (f:A->real^N) x$i) = (\y. lift(y$i)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[CONTINUOUS_AT_LIFT_COMPONENT];
    SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
                   `g:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

let HOLOMORPHIC_ON_MEASURE_INTEGRAL_OF_LOCALLY_DOMINATED =
  let MEASURE_INTEGRAL_COMPLEX_NORM_BOUND = prove
 (`!(m:A measure_space) (f:A->complex) (g:A->real).
        measure_integrable m f /\ measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> norm(f x) <= g x)
        ==> norm(measure_integral m f) <= measure_real_integral m g`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `j = measure_integral (m:A measure_space) (f:A->complex)` THEN
  SUBGOAL_THEN `?u. norm(u:complex) <= &1 /\ Re(u * j) = norm(j:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `j = Cx(&0)` THENL
     [EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_MUL_RZERO; RE_CX;
                      COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
      EXISTS_TAC `cnj j / Cx(norm(j:complex))` THEN
      SUBGOAL_THEN `~(Cx(norm(j:complex)) = Cx(&0))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
      SUBGOAL_THEN `cnj j / Cx(norm(j:complex)) * j = Cx(norm j)`
      SUBST1_TAC THENL
       [MP_TAC(SPEC `j:complex` COMPLEX_MUL_CNJ) THEN
        POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[RE_CX; COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ;
                    COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
        ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO; REAL_LE_REFL]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `u:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(j:complex) = Re(measure_integral m (\x. u * (f:A->complex) x))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[measure_integrable]) THEN
  REWRITE_TAC[measure_integral; RE_DEF] THEN
  ASM_REWRITE_TAC[measure_integrable] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
  ASM_SIMP_TAC[DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RE_DEF] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((u:complex) * f(x:A))` THEN CONJ_TAC THENL
   [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) * b <= &1 * b /\ b <= c ==> a * b <= c`)
        THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE]]) in
  let MEASURE_MEASURABLE_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N) g.
     (!n. measure_measurable m (f n)) /\
     (!x. x IN measure_carrier m ==> ((\n. f n x) --> g x) sequentially)
     ==> measure_measurable m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. open {y:real^N | ?r. inv(&k + &1) < r /\ ball(y,r) SUBSET u}`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL; IN_ELIM_THM; SUBSET; IN_BALL] THEN
    X_GEN_TAC `y:real^N` THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r - inv(&k + &1)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:real^N` THEN DISCH_TAC THEN
    EXISTS_TAC `r - dist(y:real^N,w)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:real^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`y:real^N`; `w:real^N`; `v:real^N`] DIST_TRIANGLE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (g:A->real^N) x IN u} =
    UNIONS {UNIONS {INTERS {{x | x IN measure_carrier m /\
                                 (f:num->A->real^N) (N + n) x IN
                                 {y:real^N | ?r. inv(&k + &1) < r /\
                                                 ball(y,r) SUBSET u}} |
                            n IN (:num)} | N IN (:num)} | k IN (:num)}`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `k:num` THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `N:num` THEN
    MATCH_MP_TAC MEASURE_SETS_INTERS_SEQ THEN X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `!n. measure_measurable m ((f:num->A->real^N) n)` THEN
    REWRITE_TAC[measure_measurable] THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `N + n:num`) THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `(g:A->real^N) x`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `e / &2` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN
    SUBGOAL_THEN `inv(&k + &1) < e / &2` ASSUME_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `inv(&k)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((\n. (f:num->A->real^N) n x) --> g x) sequentially`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LIM_SEQUENTIALLY] THEN BETA_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `e / &2` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `ball((g:A->real^N) x,e)` THEN
    ASM_REWRITE_TAC[SUBSET_BALLS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N + n:num`) THEN REWRITE_TAC[LE_ADD] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPEC `0`) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((\n. (f:num->A->real^N) n x) --> g x) sequentially`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LIM_SEQUENTIALLY] THEN BETA_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&k + &1)`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N + M:num`) THEN
    REWRITE_TAC[ARITH_RULE `M <= N + M:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_BALL] THEN ASM_REAL_ARITH_TAC]) in
  let hi_cauchy = prove
 (`!fh:complex->complex z0 d B.
     &0 < d /\ fh holomorphic_on ball(z0,d) /\
     (!w. w IN ball(z0,d) ==> norm(fh w) <= B)
     ==> norm(complex_derivative fh z0) <= &2 * B / d /\
         (!w. w IN cball(z0,d / &4)
              ==> norm(complex_derivative (complex_derivative fh) w) <=
                  &8 * B / d pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FACT 1 = 1 /\ FACT 2 = 2 /\
                (!f:complex->complex. higher_complex_derivative 2 f =
                     complex_derivative(complex_derivative f))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FACT; num_CONV `2`; num_CONV `1`;
                higher_complex_derivative] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w r. dist(z0:complex,w) + r < d /\ &0 < r
          ==> fh continuous_on cball(w,r) /\ fh holomorphic_on ball(w,r) /\
              &0 < r /\ (!x. norm(w - x) = r ==> norm(fh x) <= B)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z0:complex,d)` THEN
      ASM_REWRITE_TAC[SUBSET_BALLS] THEN
      MP_TAC(ISPECL [`z0:complex`; `w:complex`] DIST_SYM) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z0:complex,d)` THEN
      ASM_REWRITE_TAC[SUBSET_BALLS] THEN
      MP_TAC(ISPECL [`z0:complex`; `w:complex`] DIST_SYM) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
      MP_TAC(ISPECL [`z0:complex`; `w:complex`; `x:complex`]
        DIST_TRIANGLE) THEN
      REWRITE_TAC[dist] THEN RULE_ASSUM_TAC(REWRITE_RULE[dist]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`fh:complex->complex`; `z0:complex`; `(d:real) / &2`;
     `B:real`;
                   `1`] CAUCHY_INEQUALITY) THEN
    ASM_REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[DIST_REFL] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> x <= a ==> x <= b`) THEN
      UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC REAL_FIELD];
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`fh:complex->complex`; `w:complex`; `(d:real) / &2`;
      `B:real`;
                   `2`] CAUCHY_INEQUALITY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> x <= a ==> x <= b`) THEN
      UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC REAL_FIELD]]) in
  let hi_quad = prove
 (`!fh:complex->complex z0 d B.
     &0 < d /\ fh holomorphic_on ball(z0,d) /\
     (!w. w IN ball(z0,d) ==> norm(fh w) <= B)
     ==> !h. norm h <= d / &4
             ==> norm(fh(z0 + h) - fh z0 - h * complex_derivative fh z0) <=
                 &8 * B / d pow 2 * norm h pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fh:complex->complex`; `z0:complex`; `d:real`; `B:real`]
    hi_cauchy) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `h:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &8 * B / d pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]
      THEN
    TRANS_TAC REAL_LE_TRANS `norm((fh:complex->complex) z0)` THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  ABBREV_TAC `K = &8 * (B:real) / d pow 2` THEN
  SUBGOAL_THEN
   `(!x. x IN ball(z0,d)
         ==> ((fh:complex->complex) has_complex_derivative
              complex_derivative fh x) (at x)) /\
    (!x. x IN ball(z0,d)
         ==> (complex_derivative fh has_complex_derivative
              complex_derivative (complex_derivative fh) x) (at x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(z0:complex,d)` THEN
    ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_COMPLEX_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN cball(z0,d / &4)
        ==> norm(complex_derivative fh w - complex_derivative fh z0) <=
            K * norm(w - z0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_derivative (fh:complex->complex)`;
                   `complex_derivative (complex_derivative
                     (fh:complex->complex))`;
                   `cball(z0:complex,d / &4)`; `K:real`]
      COMPLEX_DIFFERENTIABLE_BOUND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CONVEX_CBALL] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `x IN cball(z0:complex,d / &4)` THEN
      REWRITE_TAC[IN_BALL; IN_CBALL] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_CBALL] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. (fh:complex->complex) w - w * complex_derivative fh z0`;
    `\w. complex_derivative (fh:complex->complex) w -
         Cx(&1) * complex_derivative fh z0`;
    `cball(z0:complex,norm(h:complex))`; `K * norm(h:complex)`]
   COMPLEX_DIFFERENTIABLE_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONVEX_CBALL; IN_CBALL] THEN X_GEN_TAC `x:complex` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_BALL] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_RMUL_AT THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID]];
      REWRITE_TAC[COMPLEX_MUL_LID] THEN
      TRANS_TAC REAL_LE_TRANS `K * norm(x - z0:complex)` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_CBALL] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[NORM_SUB] THEN RULE_ASSUM_TAC(REWRITE_RULE[dist])
          THEN
        ASM_REWRITE_TAC[GSYM dist]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`z0 + h:complex`; `z0:complex`]) THEN
  REWRITE_TAC[IN_CBALL; DIST_REFL; NORM_POS_LE; dist] THEN
  REWRITE_TAC[COMPLEX_RING `z0 - (z0 + h):complex = --h`;
              COMPLEX_RING `(z0 + h) - z0:complex = h`; NORM_NEG;
                REAL_LE_REFL] THEN
  REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; NORM_POS_LE] THEN EXPAND_TAC "K" THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b /\ x = y ==> a <= x ==> b <= y`) THEN
  CONJ_TAC THENL [AP_TERM_TAC THEN CONV_TAC COMPLEX_RING; CONV_TAC REAL_RING])
      in
  let hi_deriv = prove
 (`!Phi:complex->complex DD z0 r K.
     &0 < r /\
     (!h. norm h <= r ==> norm(Phi(z0 + h) - Phi z0 - DD * h) <= K * norm h
       pow 2)
     ==> (Phi has_complex_derivative DD) (at z0)`,
  (* Multivariate/canal.ml *)
  ACCEPT_TAC HAS_COMPLEX_DERIVATIVE_QUADRATIC_REMAINDER) in
  let hi_mdmeas = prove
 (`!(m:A measure_space) (f:complex->A->complex) g z0 d.
     &0 < d /\
     (!z. z IN ball(z0,d) ==> measure_measurable m (f z)) /\
     (!a. a IN measure_carrier m
          ==> (\z. f z a) holomorphic_on ball(z0,d)) /\
     (!a z. a IN measure_carrier m /\ z IN ball(z0,d)
            ==> norm(f z a) <= g a)
     ==> measure_measurable m (\a. complex_derivative (\z. f z a) z0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. &0 < d / (&4 * (&n + &1)) /\ d / (&4 * (&n + &1)) <= d /
    &4`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_LIMIT THEN
  EXISTS_TAC `\n a. (&4 * (&n + &1) / d) %
     ((f:complex->A->complex) (z0 + Cx(d / (&4 * (&n + &1)))) a -
      f z0 a)` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_CMUL THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_SUB THEN CONJ_TAC THEN REWRITE_TAC[ETA_AX]
        THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
    REWRITE_TAC[IN_BALL; dist; COMPLEX_RING `z0 - (z0 + w):complex = --w`;
                NORM_NEG; COMPLEX_NORM_CX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `z0:complex`;
                 `d:real`; `(g:A->real) a`] hi_quad) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[LIM_NULL] THEN MATCH_MP_TAC LIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&8 * (g:A->real) a / d pow 2 * d / &4) *
                  inv(&n + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx(d / (&4 * (&n + &1)))`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `c = (d:real) / (&4 * (&n + &1))` THEN
    SUBGOAL_THEN `&4 * (&n + &1) / (d:real) = inv c` SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[REAL_INV_DIV] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `inv(&n + &1) = &4 * c / (d:real)` SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC
       REAL_FIELD;
      ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(inv c % ((f:complex->A->complex) (z0 + Cx c) a - f
      z0 a) -
                       complex_derivative (\z. f z a) z0) =
                  inv c * norm(f (z0 + Cx c) a -
                               f z0 a - Cx c * complex_derivative (\z. f z a)
                                 z0)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `inv c % ((f:complex->A->complex) (z0 + Cx c) a - f z0 a) -
        complex_derivative (\z. f z a) z0 =
        inv c % (f (z0 + Cx c) a - f z0 a -
                 Cx c * complex_derivative (\z. f z a) z0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_CMUL; COMPLEX_SUB_LDISTRIB; COMPLEX_MUL_ASSOC;
                    GSYM CX_MUL] THEN
        ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID];
        REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < (c:real) ==> abs c = c`]];
      TRANS_TAC REAL_LE_TRANS `inv c * (&8 * (g:A->real) a / d
        pow 2 *
                                        norm(Cx c) pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ;
         REAL_LT_IMP_LE; COMPLEX_NORM_CX];
        REWRITE_TAC[COMPLEX_NORM_CX] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < (c:real) ==> abs c = c`] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `&0 < (c:real)` THEN UNDISCH_TAC `&0 < (d:real)` THEN
        CONV_TAC REAL_FIELD]];
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC LIM_NULL_CMUL THEN
    REWRITE_TAC[SEQ_HARMONIC_OFFSET]]) in
  let hi_mbound = prove
 (`!(m:A measure_space) (f:complex->A->complex) g z0 d.
     &0 < d /\
     (!z. z IN ball(z0,d) ==> measure_measurable m (f z)) /\
     (!a. a IN measure_carrier m
          ==> (\z. f z a) holomorphic_on ball(z0,d)) /\
     measure_real_integrable m g /\
     (!z a. z IN ball(z0,d) /\ a IN measure_carrier m
            ==> norm(f z a) <= g a)
     ==> measure_integrable m (\a. complex_derivative (\z. f z a) z0) /\
         !h. norm h <= d / &4
             ==> norm(measure_integral m (f(z0 + h)) -
                      measure_integral m (f z0) -
                      measure_integral m
                        (\a. complex_derivative (\z. f z a) z0) * h)
                 <= (&8 / d pow 2 * measure_real_integral m g) *
                    norm h pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN ball(z0,d)
                    ==> measure_integrable m ((f:complex->A->complex) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `g:A->real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m
                 (\a. complex_derivative (\z. (f:complex->A->complex) z a)
                                         z0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_DOMINATED THEN EXISTS_TAC `\a. &2 / d *
       (g:A->real) a` THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC hi_mdmeas THEN
      EXISTS_TAC `g:A->real` THEN EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `z0:complex`;
                     `d:real`; `(g:A->real) a`] hi_cauchy) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REAL_ARITH `(p:real) = q ==> x <= p ==> x <= q`) THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z0 + h IN ball(z0:complex,d)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL; dist; COMPLEX_RING `z0 - (z0 + h):complex = --h`;
                NORM_NEG] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral m ((f:complex->A->complex) (z0 + h)) -
    measure_integral m (f z0) -
    measure_integral m (\a. complex_derivative (\z. f z a) z0) * h =
    measure_integral m (\a. f (z0 + h) a - f z0 a -
                            h * complex_derivative (\z. f z a) z0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_SUB; MEASURE_INTEGRAL_COMPLEX_LMUL;
                 CENTRE_IN_BALL; ETA_AX] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_real_integral m
     (\a. (&8 / d pow 2 * norm(h:complex) pow 2) * (g:A->real) a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_COMPLEX_NORM_BOUND THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_INTEGRAL_SUB;
                 MEASURE_INTEGRAL_COMPLEX_LMUL; ETA_AX; CENTRE_IN_BALL] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `z0:complex`;
                   `d:real`; `(g:A->real) a`] hi_quad) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(p:real) = q ==> x <= p ==> x <= q`) THEN
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]) in
  prove
 (`!(m:A measure_space) (f:complex->A->complex) u.
      open u /\
      (!z. z IN u ==> measure_measurable m (f z)) /\
      (!a. a IN measure_carrier m ==> (\z. f z a) holomorphic_on u) /\
      (!z0. z0 IN u
            ==> ?e g. &0 < e /\ measure_real_integrable m g /\
                      !z a. z IN ball(z0,e) /\ a IN measure_carrier m
                            ==> norm(f z a) <= g a)
      ==> (\z. measure_integral m (f z)) holomorphic_on u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
  X_GEN_TAC `z0:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real`
   (X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:complex->A->complex`; `g:A->real`;
                 `z0:complex`; `min (e0:real) r`] hi_mbound) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `ball(z0:complex,min e0 r) SUBSET u /\
                  ball(z0,min e0 r) SUBSET ball(z0,e0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS `ball(z0:complex,r)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET];
    ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `measure_integral m
               (\a. complex_derivative (\z. (f:complex->A->complex) z a)
                                       z0)` THEN
  MATCH_MP_TAC hi_deriv THEN
  MAP_EVERY EXISTS_TAC
   [`min e0 r / &4`;
    `&8 / min e0 r pow 2 * measure_real_integral m (g:A->real)`] THEN
  CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC]);;
