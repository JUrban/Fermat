(* ========================================================================= *)
(* Sums of inverse powers of the integers in a residue class mod N.          *)
(* (1) For N <> 0, k >= 2 and an integer a, the sum over the integers        *)
(* d == a (mod N) of 1/d^k (as a zsums; the term d = 0 is 0) is              *)
(* -(2 pi i)^k/(k! N) times the sum over r < N of e(-r a/N) B_k(r/N), where  *)
(* e(x) = cexp(2 pi i x) and B_k is bernoulli k of realanalysis.ml.          *)
(* (2) For N >= 3 the sum S over d == 1 (mod N) of 1/d^3 is nonzero, and for *)
(* some a both N^a * (2/(2 pi i)^3 * S) and N^a times its inverse are        *)
(* algebraic integers (complex_algebraic_integer of FLT/mf_heckering.ml).    *)
(*                                                                           *)
(* Route: (1) the Fourier series of the 1-periodic function B_k(frac x),     *)
(* k >= 2 (the zsums over n of e(n x)/n^k is -(2 pi i)^k/k! B_k(x) on        *)
(* [0,1]), from the Lipschitz Fourier convergence theorem of 100/fourier.ml, *)
(* the coefficients -k!/(2 pi i n)^k coming by repeated integration by       *)
(* parts; the indicator of d == a (mod N) is (1/N) sum_r e(-r a/N) e(r d/N). *)
(* (2) k = 3, a = 1: with w = e(-1/N), B_3(x) = x(2x-1)(x-1)/2 and three     *)
(* summations by parts give 2/(2 pi i)^3 S = w(1+w)/(N^3 (1-w)^3), with      *)
(* w <> 0, 1, -1 for N >= 3. N = (1-w) c and N = (1-w^2) c' with c, c' in    *)
(* Z[w] give N^6 x = c^3 w (1+w) and N^6/x = N^8 (1-w)^4 c' w^(N-1), which   *)
(* are integral since the integral elements over the integers form a         *)
(* subring (ANT/integral.ml).                                                *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_heckering.ml";;
needs "ANT/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* TSUM_INTCAST_POW_INV_EQ_SUM_BERNOULLIFUN: the sum over the class is the   *)
(* zsums of the indicator-weighted terms (the term d = 0 is inv 0 = 0). The  *)
(* helpers QHB_ are local lets.                                              *)
(* ------------------------------------------------------------------------- *)

let TSUM_INTCAST_POW_INV_EQ_SUM_BERNOULLIFUN =
  let QHB_BERN_SEG = prove
   (`!k m s. ~(k = 1) /\ integer m /\ m <= s /\ s <= m + &1
             ==> bernoulli k (frac s) = bernoulli k (s - m)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:real = m + &1` THENL
     [SUBGOAL_THEN `frac(s:real) = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_FRAC_ZERO THEN ASM_SIMP_TAC[INTEGER_CLOSED];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_ARITH `((m:real) + &1) - m = &1`; BERNOULLI_1];
      AP_TERM_TAC THEN REWRITE_TAC[GSYM FRAC_UNIQUE] THEN
      REWRITE_TAC[REAL_ARITH `(s:real) - (s - m) = m`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]) in
  let QHB_BERN_LIP = prove
   (`!k. 2 <= k
         ==> ?M. &0 < M /\
                 !u v. abs(bernoulli k (frac u) - bernoulli k (frac v)) <=
                       M * abs(u - v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(k = 1)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `?B. &0 < B /\
          !y. y IN real_interval[&0,&1] ==> abs(&k * bernoulli (k - 1) y) <= B`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `IMAGE (\y. &k * bernoulli (k - 1) y) (real_interval[&0,&1])`
        REAL_BOUNDED_POS) THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC REAL_COMPACT_IMP_BOUNDED THEN
      MATCH_MP_TAC REAL_COMPACT_CONTINUOUS_IMAGE THEN
      REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_ON_BERNOULLI];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y z. y IN real_interval[&0,&1] /\ z IN real_interval[&0,&1]
            ==> abs(bernoulli k y - bernoulli k z) <= B * abs(y - z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_DIFFERENTIABLE_BOUND THEN
      EXISTS_TAC `\y. &k * bernoulli (k - 1) y` THEN
      ASM_SIMP_TAC[IS_REALINTERVAL_INTERVAL; HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
          ETA_AX;
                   HAS_REAL_DERIVATIVE_BERNOULLI];
      ALL_TAC] THEN
    EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!u v. u <= v
            ==> abs(bernoulli k (frac u) - bernoulli k (frac v)) <=
                B * abs(u - v)`
    ASSUME_TAC THENL
     [ALL_TAC;
      REPEAT GEN_TAC THEN DISJ_CASES_TAC(REAL_ARITH `(u:real) <= v \/ v <= u`)
      THENL [ASM_SIMP_TAC[]; ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
          ASM_SIMP_TAC[]]]
    THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `u:real` FLOOR) THEN MP_TAC(SPEC `v:real` FLOOR) THEN
    ABBREV_TAC `a = floor u` THEN ABBREV_TAC `b = floor v` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `bernoulli k (frac u) = bernoulli k (u - a)` SUBST1_TAC THENL
     [MATCH_MP_TAC QHB_BERN_SEG THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(v:real) <= a + &1` THENL
     [SUBGOAL_THEN `bernoulli k (frac v) = bernoulli k (v - a)` SUBST1_TAC THENL
       [MATCH_MP_TAC QHB_BERN_SEG THEN ASM_REWRITE_TAC[] THEN
           ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`u - a:real`; `v - a:real`]) THEN
      REWRITE_TAC[IN_REAL_INTERVAL;
                  REAL_ARITH `(u - a) - (v - a) = u - v:real`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `bernoulli k (frac v) = bernoulli k (v - b)` SUBST1_TAC THENL
     [MATCH_MP_TAC QHB_BERN_SEG THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:real) + &1 <= b` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LT_INTEGERS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `bernoulli k (&1) = bernoulli k (&0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[BERNOULLI_1]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u - a:real`; `&1:real`]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&0:real`; `v - b:real`]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `abs(u - (a:real) - &1) = &1 - (u - a) /\ abs(&0 - (v - b)) =
        v - b /\
                  abs(u - v) = v - u`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `b - (a + &1):real`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN
    UNDISCH_TAC `bernoulli k (&1) = bernoulli k (&0)` THEN
    ASM_REAL_ARITH_TAC) in
  let QHB_PERIODIC_SHIFT = prove
   (`!h i. (!x. h(x + &2 * pi) = h x) /\
           ((\u. h(&2 * pi * u)) has_real_integral i) (real_interval[&0,&1])
           ==> (h has_real_integral (&2 * pi * i)) (real_interval[--pi,pi])`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h has_real_integral (&2 * pi * i)) (real_interval[&0,&2 *
        pi])`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\u. (h:real->real)(&2 * pi * u)`; `i:real`; `&0:real`;
         `&1:real`;
                     `inv(&2 * pi)`] HAS_REAL_INTEGRAL_STRETCH) THEN
      ASM_REWRITE_TAC[REAL_INV_EQ_0; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ;
          ARITH_EQ;
                      REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL] THEN
      SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_ENTIRE; PI_NZ;
          REAL_OF_NUM_EQ;
               ARITH_EQ; REAL_MUL_LID; ETA_AX] THEN
      REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY; REAL_ABS_INV; REAL_INV_INV] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POS; PI_POS_LE; REAL_MUL_RZERO; REAL_MUL_RID]
          THEN
      SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pi` o MATCH_MP HAS_REAL_INTEGRAL_OFFSET) THEN
    REWRITE_TAC[REAL_ARITH `&0 - pi = --pi /\ &2 * pi - pi = pi`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\x. (h:real->real)(x + pi)`; `&2 * pi * i`; `--pi`; `pi`;
                   `--pi`] HAS_REAL_INTEGRAL_PERIODIC_OFFSET) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(x + --pi) + pi = x`;
                    REAL_ARITH `(x + pi - --pi) + pi = (x + pi) + &2 * pi`] THEN
    REWRITE_TAC[ETA_AX]) in
  let QHB_FTC01 = prove
   (`!f f'. (!x. (f has_real_derivative f' x) (atreal x))
            ==> (f' has_real_integral (f(&1) - f(&0))) (real_interval[&0,&1])`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    ASM_SIMP_TAC[REAL_POS; HAS_REAL_DERIVATIVE_ATREAL_WITHIN]) in
  let QHB_TRIG_INT01 = prove
   (`!c. ~(c = &0) /\ sin c = &0 /\ cos c = &1
         ==> ((\u. bernoulli 0 u * cos(c * u)) has_real_integral &0)
               (real_interval[&0,&1]) /\
             ((\u. bernoulli 0 u * sin(c * u)) has_real_integral &0)
               (real_interval[&0,&1])`,
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`\u. sin(c * u) / c`; `\u. bernoulli 0 u * cos(c * u)`]
        QHB_FTC01);
      MP_TAC(ISPECL [`\u. --cos(c * u) / c`; `\u. bernoulli 0 u * sin(c * u)`]
        QHB_FTC01)] THEN
    BETA_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; SIN_0; COS_0] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_SUB_REFL; REAL_NEG_0] THEN
    REWRITE_TAC[REAL_ARITH `--(&1) * inv c - --(&1) * inv c = &0`] THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN REAL_DIFF_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
    UNDISCH_TAC `~((c:real) = &0)` THEN CONV_TAC REAL_FIELD) in
  let QHB_BERN_TRIG_INT = prove
   (`!c k. ~(c = &0) /\ sin c = &0 /\ cos c = &1
           ==> ?I J. ((\u. bernoulli k u * cos(c * u)) has_real_integral I)
                       (real_interval[&0,&1]) /\
                     ((\u. bernoulli k u * sin(c * u)) has_real_integral J)
                       (real_interval[&0,&1]) /\
                     Cx I - ii * Cx J =
                     (if k = 0 then Cx(&0)
                      else --Cx(&(FACT k)) / (ii * Cx c) pow k)`,
    GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&0:real`; `&0:real`] THEN
         ASM_SIMP_TAC[QHB_TRIG_INT01] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `I0:real` (X_CHOOSE_THEN `J0:real`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `((\u. inv c * ((&(SUC k) * bernoulli k u * sin(c * u) +
                       c * bernoulli (SUC k) u * cos(c * u)) -
                      &(SUC k) * (bernoulli k u * sin(c * u))))
       has_real_integral
       (inv c * ((bernoulli (SUC k) (&1) * sin(c * &1) -
                  bernoulli (SUC k) (&0) * sin(c * &0)) - &(SUC k) * J0)))
      (real_interval[&0,&1])`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\u. bernoulli (SUC k) u * sin(c * u)`;
                       `\u. &(SUC k) * bernoulli k u * sin(c * u) +
                            c * bernoulli (SUC k) u * cos(c * u)`] QHB_FTC01)
                                THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
        REAL_DIFF_TAC THEN REWRITE_TAC[SUC_SUB1] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\u. inv c * (&(SUC k) * (bernoulli k u * cos(c * u)) -
                      (&(SUC k) * bernoulli k u * cos(c * u) -
                       c * bernoulli (SUC k) u * sin(c * u))))
       has_real_integral
       (inv c * (&(SUC k) * I0 -
                 (bernoulli (SUC k) (&1) * cos(c * &1) -
                  bernoulli (SUC k) (&0) * cos(c * &0)))))
      (real_interval[&0,&1])`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`\u. bernoulli (SUC k) u * cos(c * u)`;
                       `\u. &(SUC k) * bernoulli k u * cos(c * u) -
                            c * bernoulli (SUC k) u * sin(c * u)`] QHB_FTC01)
                                THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
        REAL_DIFF_TAC THEN REWRITE_TAC[SUC_SUB1] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `inv c * ((bernoulli (SUC k) (&1) * sin(c * &1) -
                  bernoulli (SUC k) (&0) * sin(c * &0)) - &(SUC k) * J0)` THEN
    EXISTS_TAC `inv c * (&(SUC k) * I0 -
                 (bernoulli (SUC k) (&1) * cos(c * &1) -
                  bernoulli (SUC k) (&0) * cos(c * &0)))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
      EXISTS_TAC `\u. inv c * ((&(SUC k) * bernoulli k u * sin(c * u) +
                       c * bernoulli (SUC k) u * cos(c * u)) -
                      &(SUC k) * (bernoulli k u * sin(c * u)))` THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC `~((c:real) = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
      EXISTS_TAC `\u. inv c * (&(SUC k) * (bernoulli k u * cos(c * u)) -
                      (&(SUC k) * bernoulli k u * cos(c * u) -
                       c * bernoulli (SUC k) u * sin(c * u)))` THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC `~((c:real) = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[NOT_SUC; REAL_MUL_RID; REAL_MUL_RZERO; SIN_0; COS_0] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID; REAL_SUB_REFL;
        REAL_SUB_LZERO] THEN
    SUBGOAL_THEN `bernoulli (SUC k) (&1) - bernoulli (SUC k) (&0) =
                  if k = 0 then &1 else &0` SUBST1_TAC THENL
     [REWRITE_TAC[BERNOULLI_1; ARITH_RULE `SUC k = 1 <=> k = 0`] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; CX_MUL; CX_INV; CX_SUB; CX_NEG;
                complex_pow] THEN
    SUBGOAL_THEN `~((ii * Cx c) pow k = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; II_NZ; CX_INJ];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx c = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ]; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN MP_TAC II_NZ THEN
    UNDISCH_TAC `Cx I0 - ii * Cx J0 =
                 (if k = 0 then Cx(&0)
                  else --Cx(&(FACT k)) / (ii * Cx c) pow k)` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[FACT; complex_pow; ARITH_RULE `SUC 0 = 1`] THEN
      CONV_TAC COMPLEX_FIELD;
      CONV_TAC COMPLEX_FIELD]) in
  let QHB_FRAC_ADD1 = prove
   (`!y. frac(y + &1) = frac y`,
    GEN_TAC THEN ONCE_REWRITE_TAC[GSYM FRAC_UNIQUE] THEN
    REWRITE_TAC[FRAC_FLOOR; REAL_ARITH `((y:real) + &1) - (y - f) = f + &1`]
        THEN
    MP_TAC(SPEC `y:real` FLOOR) THEN SIMP_TAC[INTEGER_CLOSED] THEN
    REAL_ARITH_TAC) in
  let QHB_PBERN_BASIC = prove
   (`!k. 2 <= k
         ==> (!x. bernoulli k (frac((x + &2 * pi) / (&2 * pi))) =
                  bernoulli k (frac(x / (&2 * pi)))) /\
             (?M. &0 < M /\
                  !x t. abs(bernoulli k (frac(x / (&2 * pi))) -
                            bernoulli k (frac(t / (&2 * pi)))) <= M * abs(x -
                                t)) /\
             (\t. bernoulli k (frac(t / (&2 * pi))))
               absolutely_real_integrable_on real_interval[--pi,pi]`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&2 * pi = &0)` ASSUME_TAC THENL
     [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[REAL_FIELD `~(c = &0) ==> (x + c) / c = x / c + &1`;
                   QHB_FRAC_ADD1];
      FIRST_ASSUM(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC o
        MATCH_MP QHB_BERN_LIP) THEN
      EXISTS_TAC `M / (&2 * pi)` THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH] THEN
      REPEAT GEN_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x / (&2 * pi)`; `t / (&2 * pi)`]) THEN
      MATCH_MP_TAC(REAL_ARITH `(b:real) = c ==> (a:real) <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL; REAL_ABS_INV]
          THEN
      SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[real_continuous_on] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `(e:real) / (M:real)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x':real`; `x:real`]) THEN
      UNDISCH_TAC `abs(x' - x:real) < e / M` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC]) in
  let QHB_PBERN_INT = prove
   (`!k g R. 2 <= k /\ (!x. g(x + &2 * pi) = g x) /\
             ((\u. bernoulli k u * g(&2 * pi * u)) has_real_integral R)
               (real_interval[&0,&1])
             ==> ((\x. g x * bernoulli k (frac(x / (&2 * pi))))
                 has_real_integral
                  (&2 * pi * R)) (real_interval[--pi,pi])`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\x. (g:real->real) x * bernoulli k (frac(x / (&2 * pi)))`;
                   `R:real`] QHB_PERIODIC_SHIFT) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP QHB_PBERN_BASIC) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
      EXISTS_TAC `\u. bernoulli k u * (g:real->real)(&2 * pi * u)` THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN BETA_TAC THEN X_GEN_TAC `u:real`
          THEN STRIP_TAC THEN
      SUBGOAL_THEN `(&2 * pi * u) / (&2 * pi) = u` SUBST1_TAC THENL
       [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MP_TAC(SPECL [`k:num`; `&0:real`; `u:real`] QHB_BERN_SEG) THEN
      ASM_REWRITE_TAC[INTEGER_CLOSED; REAL_SUB_RZERO; REAL_ADD_LID] THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `2 <= k` THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC]]) in
  let QHB_PBERN_FC = prove
   (`!k m Ic Js t.
       2 <= k /\
       ((\u. bernoulli k u * cos((&2 * pi * &(m + 1)) * u)) has_real_integral
           Ic)
         (real_interval[&0,&1]) /\
       ((\u. bernoulli k u * sin((&2 * pi * &(m + 1)) * u)) has_real_integral
           Js)
         (real_interval[&0,&1])
       ==> fourier_coefficient (\t. bernoulli k (frac(t / (&2 * pi)))) (2 * m +
           1) *
           trigonometric_set (2 * m + 1) t +
           fourier_coefficient (\t. bernoulli k (frac(t / (&2 * pi)))) (2 * m +
               2) *
           trigonometric_set (2 * m + 2) t =
           &2 * Js * sin(&(m + 1) * t) + &2 * Ic * cos(&(m + 1) * t)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[fourier_coefficient; orthonormal_coefficient; l2product;
                trigonometric_set] THEN
    SUBGOAL_THEN
     `real_integral (real_interval[--pi,pi])
        (\x. sin(&(m + 1) * x) / sqrt pi * bernoulli k (frac(x / (&2 * pi)))) =
      &2 * pi * (inv(sqrt pi) * Js) /\
      real_integral (real_interval[--pi,pi])
        (\x. cos(&(m + 1) * x) / sqrt pi * bernoulli k (frac(x / (&2 * pi)))) =
      &2 * pi * (inv(sqrt pi) * Ic)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC QHB_PBERN_INT THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL
       [GEN_TAC THEN
        REWRITE_TAC[REAL_ARITH `&(m + 1) * (x + &2 * pi) =
                                &(m + 1) * x + (&2 * pi) * &(m + 1)`] THEN
        SIMP_TAC[SIN_ADD; COS_ADD; SIN_INTEGER_2PI; COS_INTEGER_2PI;
                 INTEGER_CLOSED] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
        EXISTS_TAC `\u. inv(sqrt pi) *
                        (bernoulli k u * sin((&2 * pi * &(m + 1)) * u))` THEN
        ASM_SIMP_TAC[HAS_REAL_INTEGRAL_LMUL] THEN BETA_TAC THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_ARITH `&(m + 1) * (&2 * pi * x) =
                                (&2 * pi * &(m + 1)) * x`] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC QHB_PBERN_INT THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL
       [GEN_TAC THEN
        REWRITE_TAC[REAL_ARITH `&(m + 1) * (x + &2 * pi) =
                                &(m + 1) * x + (&2 * pi) * &(m + 1)`] THEN
        SIMP_TAC[SIN_ADD; COS_ADD; SIN_INTEGER_2PI; COS_INTEGER_2PI;
                 INTEGER_CLOSED] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
        EXISTS_TAC `\u. inv(sqrt pi) *
                        (bernoulli k u * cos((&2 * pi * &(m + 1)) * u))` THEN
        ASM_SIMP_TAC[HAS_REAL_INTEGRAL_LMUL] THEN BETA_TAC THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_ARITH `&(m + 1) * (&2 * pi * x) =
                                (&2 * pi * &(m + 1)) * x`] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(SPEC `pi` SQRT_POW_2) THEN MP_TAC(SPEC `pi` SQRT_EQ_0) THEN
    MP_TAC PI_POS THEN SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_IMP_NZ] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `sqrt pi pow 2 = pi` THEN
    UNDISCH_TAC `~(sqrt pi = &0)` THEN CONV_TAC REAL_FIELD) in
  let QHB_PBERN_FC0 = prove
   (`!k t. 2 <= k
           ==> fourier_coefficient (\t. bernoulli k (frac(t / (&2 * pi)))) 0 *
               trigonometric_set 0 t = &0`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[fourier_coefficient; orthonormal_coefficient; l2product;
                trigonometric_set] THEN
    SUBGOAL_THEN
     `real_integral (real_interval[--pi,pi])
        (\x. cos(&0 * x) / sqrt(&2 * pi) * bernoulli k (frac(x / (&2 * pi)))) =
      &2 * pi * &0`
    (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC QHB_PBERN_INT THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\u. bernoulli k u * cos(&0) / sqrt(&2 * pi)` THEN
    REWRITE_TAC[real_div] THEN
    MP_TAC(SPEC `k:num` HAS_REAL_INTEGRAL_BERNOULLI) THEN
    COND_CASES_TAC THENL [UNDISCH_TAC `2 <= k` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `cos(&0) * inv(sqrt(&2 * pi))` o
      MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_ASSOC]) in
  let QHB_ZFOLD_TERM = prove
   (`!k j x a b.
       ~(j = 0) /\
       Cx a - ii * Cx b = --Cx(&(FACT k)) / (ii * Cx(&2 * pi * &j)) pow k
       ==> zfold (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x)) *
                      inv(Cx(real_of_int n) pow k)) j =
           --((Cx(&2) * Cx pi * ii) pow k) / Cx(&(FACT k)) *
           Cx(&2 * b * sin(&j * (&2 * pi * x)) + &2 * a * cos(&j * (&2 * pi *
               x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `cnj`) THEN
    REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_CX; CNJ_II; CNJ_DIV; CNJ_NEG; CNJ_POW]
        THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[zfold; int_of_num_th; int_neg_th; REAL_MUL_LNEG; CX_NEG]
        THEN
    SUBGOAL_THEN `Cx(&2) * Cx pi * ii * --Cx(&j * x) =
                  ii * --Cx(&j * (&2 * pi * x)) /\
                  Cx(&2) * Cx pi * ii * Cx(&j * x) = ii * Cx(&j * (&2 * pi *
                      x))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[CEXP_EULER; CCOS_NEG; CSIN_NEG; GSYM CX_COS; GSYM CX_SIN] THEN
    UNDISCH_TAC `Cx a - ii * Cx b =
                 --Cx(&(FACT k)) / (ii * Cx(&2 * pi * &j)) pow k` THEN
    UNDISCH_TAC `Cx a - --ii * Cx b =
                 --Cx(&(FACT k)) / (--ii * Cx(&2 * pi * &j)) pow k` THEN
    SUBGOAL_THEN `ii * Cx(&2 * pi * &j) = (Cx(&2) * Cx pi * ii) * Cx(&j) /\
                  --ii * Cx(&2 * pi * &j) = --((Cx(&2) * Cx pi * ii) * Cx(&j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_NEG; CX_ADD; CX_MUL;
                ISPECL [`Cx(&2) * Cx pi * ii`; `Cx(&j)`; `k:num`]
                    COMPLEX_POW_MUL] THEN
    SUBGOAL_THEN `~((Cx(&2) * Cx pi * ii) pow k = Cx(&0)) /\
                  ~(Cx(&j) pow k = Cx(&0)) /\ ~(Cx(&(FACT k)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_NZ;
                  REAL_OF_NUM_EQ; FACT_NZ] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD) in
  let QHB_BERN_FOURIER = prove
   (`!k x. 2 <= k /\ &0 <= x /\ x <= &1
           ==> zsums (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x)) *
                          inv(Cx(real_of_int n) pow k))
                     (--((Cx(&2) * Cx pi * ii) pow k) / Cx(&(FACT k)) *
                      Cx(bernoulli k x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?Ic Js. !m. ((\u. bernoulli k u * cos((&2 * pi * &(m + 1)) * u))
                   has_real_integral Ic m) (real_interval[&0,&1]) /\
                  ((\u. bernoulli k u * sin((&2 * pi * &(m + 1)) * u))
                   has_real_integral Js m) (real_interval[&0,&1]) /\
                  Cx(Ic m) - ii * Cx(Js m) =
                  --Cx(&(FACT k)) / (ii * Cx(&2 * pi * &(m + 1))) pow k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
      MP_TAC(SPECL [`&2 * pi * &(m + 1)`; `k:num`] QHB_BERN_TRIG_INT) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ; ARITH_EQ; ADD_EQ_0] THEN
        REWRITE_TAC[REAL_MUL_ASSOC] THEN
        SIMP_TAC[SIN_INTEGER_2PI; COS_INTEGER_2PI; INTEGER_CLOSED];
        ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k = 0)`]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. vsum(0..m) (zfold (\n. cexp(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int n * x)) *
                                 inv(Cx(real_of_int n) pow k))) =
          --((Cx(&2) * Cx pi * ii) pow k) / Cx(&(FACT k)) *
          Cx(sum(0..2 * m)
               (\i. fourier_coefficient (\t. bernoulli k (frac(t / (&2 * pi))))
                   i *
                    trigonometric_set i (&2 * pi * x)))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[VSUM_SING_NUMSEG; SUM_SING_NUMSEG; MULT_CLAUSES] THEN
        ASM_SIMP_TAC[QHB_PBERN_FC0; zfold; int_of_num_th; COMPLEX_POW_ZERO;
                     ARITH_RULE `2 <= k ==> ~(k = 0)`; COMPLEX_INV_0;
                     COMPLEX_MUL_RZERO];
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `2 * SUC m = SUC(SUC(2 * m))`] THEN
      REWRITE_TAC[VSUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0] THEN
      REWRITE_TAC[ARITH_RULE `SUC(SUC(2 * m)) = 2 * m + 2`;
                  ARITH_RULE `SUC(2 * m + 1) = 2 * m + 2`;
                  ARITH_RULE `SUC(2 * m) = 2 * m + 1`; ADD1] THEN
      ASM_REWRITE_TAC[GSYM REAL_ADD_ASSOC] THEN
      MP_TAC(SPECL [`k:num`; `m:num`; `(Ic:num->real) m`; `(Js:num->real) m`;
                    `&2 * pi * x`] QHB_PBERN_FC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`k:num`; `m + 1`; `x:real`; `(Ic:num->real) m`;
                    `(Js:num->real) m`] QHB_ZFOLD_TERM) THEN
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\m. sum(0..2 * m)
              (\i. fourier_coefficient (\t. bernoulli k (frac(t / (&2 * pi))))
                  i *
                   trigonometric_set i (&2 * pi * x))) ---> bernoulli k x)
      sequentially`
    ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QHB_PBERN_BASIC) THEN
      ASM_SIMP_TAC[FOURIER_SUM_LIMIT_PAIR] THEN
      SUBGOAL_THEN `bernoulli k x =
                    (\t. bernoulli k (frac(t / (&2 * pi)))) (&2 * pi * x)`
      SUBST1_TAC THENL
       [BETA_TAC THEN
        SUBGOAL_THEN `(&2 * pi * x) / (&2 * pi) = x` SUBST1_TAC THENL
         [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        MP_TAC(SPECL [`k:num`; `&0:real`; `x:real`] QHB_BERN_SEG) THEN
        ASM_REWRITE_TAC[INTEGER_CLOSED; REAL_SUB_RZERO; REAL_ADD_LID] THEN
        ANTS_TAC THENL [UNDISCH_TAC `2 <= k` THEN ARITH_TAC; SIMP_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC LIPSCHITZ_FOURIER_CONVERGENCE_PERIODIC THEN
      EXISTS_TAC `&1:real` THEN EXISTS_TAC `M:real` THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[zsums; sums; FROM_0; INTER_UNIV] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[REALLIM_COMPLEX]) THEN
    REWRITE_TAC[o_DEF] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC) in
  let QHB_ROOTS_INT = prove
   (`!N (d:int) (a:int). ~(N = 0)
       ==> vsum(0..N-1)
             (\r. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) / &N))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d * (&r / &N)))) =
           if (d == a) (mod &N) then Cx(&N) else Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`d - a:int`; `&N:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    ABBREV_TAC `q = (d - a) div &N` THEN
    ABBREV_TAC `t = (d - a) rem &N` THEN STRIP_TAC THEN
    MP_TAC(ISPEC `t:int` INT_OF_NUM_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
    SUBGOAL_THEN `((d:int) == a) (mod &N) <=> s = 0` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      SUBST1_TAC(SYM(ASSUME `(d - a) rem &N = &s`)) THEN
      REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) / &N))) *
          cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d * (&r / &N))) =
          cexp(Cx(&2) * Cx pi * ii * Cx(&s) / Cx(&N)) pow r`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `r:num` THEN REWRITE_TAC[GSYM CEXP_ADD; GSYM CEXP_N] THEN
      SUBGOAL_THEN
       `--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) / &N)) +
        Cx(&2) * Cx pi * ii * Cx(real_of_int d * (&r / &N)) =
        Cx(&2 * real_of_int(&r * q) * pi) * ii +
        Cx(&r) * (Cx(&2) * Cx pi * ii * Cx(&s) / Cx(&N))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `d - a:int = q * &N + &s` THEN
        DISCH_THEN(MP_TAC o AP_TERM `Cx` o AP_TERM `real_of_int`) THEN
        REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th] THEN
        REWRITE_TAC[CX_SUB; CX_ADD; CX_MUL; CX_DIV] THEN
        SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
         [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[CEXP_ADD] THEN
      SIMP_TAC[CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `s:num`] ROOT_UNITY_SUM) THEN
    ASM_REWRITE_TAC[NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `N divides s <=> s = 0` (fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THEN SIMP_TAC[DIVIDES_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC) in
  let QHB_ZSUMS_VSUM = prove
   (`!f l n. (!r. r <= n ==> zsums (\d. f r d) (l r))
             ==> zsums (\d. vsum(0..n) (\r. f r d)) (vsum(0..n) l)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL; ETA_AX];
      MATCH_MP_TAC ZSUMS_ADD THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[ARITH_RULE `r <= n ==> r
           <= SUC n`];
        FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL]]]) in
  prove
   (`!N k (a:int). ~(N = 0) /\ 2 <= k
       ==> zsums (\d. if (d == a) (mod &N) then inv(Cx(real_of_int d) pow k)
           else Cx(&0))
                 (--((Cx(&2) * Cx pi * ii) pow k) / (Cx(&(FACT k)) * Cx(&N)) *
                  vsum(0..N-1) (\r. cexp(--(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(&r * a) / &N))) *
                                    Cx(bernoulli k (&r / &N))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    MATCH_MP_TAC ZSUMS_EQ THEN
    EXISTS_TAC
     `\d. vsum(0..N-1)
            (\r. (inv(Cx(&N)) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) / &N))))
                      *
                 (cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d * (&r / &N))) *
                  inv(Cx(real_of_int d) pow k)))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `d:int` THEN BETA_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum(0..N-1)
          (\r. (inv(Cx(&N)) * inv(Cx(real_of_int d) pow k)) *
               (cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) / &N))) *
                cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d * (&r / &N)))))`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      ASM_SIMP_TAC[QHB_ROOTS_INT] THEN COND_CASES_TAC THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `--((Cx(&2) * Cx pi * ii) pow k) / (Cx(&(FACT k)) * Cx(&N)) *
      vsum(0..N-1) (\r. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) /
          &N))) *
                        Cx(bernoulli k (&r / &N))) =
      vsum(0..N-1) (\r. (inv(Cx(&N)) *
                         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&r * a) /
                             &N)))) *
                        (--((Cx(&2) * Cx pi * ii) pow k) / Cx(&(FACT k)) *
                         Cx(bernoulli k (&r / &N))))`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `~(Cx(&(FACT k)) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC QHB_ZSUMS_VSUM THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC ZSUMS_CMUL THEN
    MATCH_MP_TAC QHB_BERN_FOURIER THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LE_LDIV_EQ; REAL_OF_NUM_LT;
                 ARITH_RULE `~(N = 0) ==> 0 < N`; REAL_MUL_LID; REAL_OF_NUM_LE]
                     THEN
    ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* TSUM_INV_CUBE_CONGR_ONE_NE_ZERO_AND_EXISTS_ISINTEGRAL: the sum over d ==  *)
(* 1 (mod N) is the ?S with its zsums; integrality over the integers is      *)
(* complex_algebraic_integer of FLT/mf_heckering.ml, reached from            *)
(* integral_element (integer_ring,complex_ring) by QHB_CAI_OF_IE. The        *)
(* helpers QHB_ are local lets.                                              *)
(* ------------------------------------------------------------------------- *)

let TSUM_INV_CUBE_CONGR_ONE_NE_ZERO_AND_EXISTS_ISINTEGRAL =
  let QHB_CAI_OF_IE = prove
   (`!z. integral_element (integer_ring,complex_ring) (ring_of_int
       complex_ring) z
         ==> complex_algebraic_integer z`,
    GEN_TAC THEN
    MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_ELEMENT_EXPLICIT th])
        THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; COMPLEX_RING_OF_INT;
             COMPLEX_RING_SUM; FINITE_NUMSEG_LT; IN_UNIV] THEN
    REWRITE_TAC[complex_algebraic_integer] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`n - 1`; `\i. --((c:num->int) i)`] THEN
    SUBGOAL_THEN `SUC(n - 1) = n /\ {i:num | i < n} = 0..n-1`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `!a b:complex. a = --b <=> a + b = Cx(&0)`] THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let QHB_IE_ROOT1 = prove
   (`!(w:complex) N. ~(N = 0) /\ w pow N = Cx(&1)
         ==> integral_element (integer_ring,complex_ring) (ring_of_int
             complex_ring) w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_ELEMENT_EXPLICIT th])
        THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; COMPLEX_RING_OF_INT;
             COMPLEX_RING_SUM; FINITE_NUMSEG_LT; IN_UNIV; INTEGER_RING] THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `\i:num. if i = 0 then --(&1:int) else &0`]
        THEN
    ASM_REWRITE_TAC[LT_NZ] THEN
    SUBGOAL_THEN
     `vsum {i:num | i < N}
        (\i. Cx(real_of_int(if i = 0 then --(&1:int) else &0)) * (w:complex)
            pow i) =
      vsum {i:num | i < N} (\i. if i = 0 then --Cx(&1) else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; complex_pow;
                      COMPLEX_MUL_RID; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[LT_NZ] THEN
      CONV_TAC COMPLEX_RING]) in
  let QHB_IE_INT = prove
   (`!k. integral_element (integer_ring,complex_ring) (ring_of_int complex_ring)
           (Cx(real_of_int k))`,
    GEN_TAC THEN
    SUBGOAL_THEN `Cx(real_of_int k) = ring_of_int complex_ring k` SUBST1_TAC
        THENL
     [REWRITE_TAC[COMPLEX_RING_OF_INT]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV])
        in
  let QHB_IE_CLAUSES = prove
   (`(!x y. integral_element (integer_ring,complex_ring) (ring_of_int
       complex_ring) x /\
            integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring) y
            ==> integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring)
                  (x + y)) /\
     (!x y. integral_element (integer_ring,complex_ring) (ring_of_int
         complex_ring) x /\
            integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring) y
            ==> integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring)
                  (x * y)) /\
     (!x y. integral_element (integer_ring,complex_ring) (ring_of_int
         complex_ring) x /\
            integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring) y
            ==> integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring)
                  (x - y)) /\
     (!x. integral_element (integer_ring,complex_ring) (ring_of_int
         complex_ring) x
          ==> integral_element (integer_ring,complex_ring) (ring_of_int
              complex_ring)
                (--x)) /\
     (!x n. integral_element (integer_ring,complex_ring) (ring_of_int
         complex_ring) x
            ==> integral_element (integer_ring,complex_ring) (ring_of_int
                complex_ring)
                  (x pow n))`,
    MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    FIRST (map (fun th ->
      MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int
          complex_ring`] th) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB; COMPLEX_RING_POW]
          THEN
      MESON_TAC[] THEN NO_TAC)
     [INTEGRAL_ELEMENT_ADD; INTEGRAL_ELEMENT_MUL; INTEGRAL_ELEMENT_SUB;
      INTEGRAL_ELEMENT_NEG; INTEGRAL_ELEMENT_POW])) in
  let QHB_IE_VSUM = prove
   (`!(f:num->complex) n.
          (!i. i <= n ==> integral_element (integer_ring,complex_ring)
                            (ring_of_int complex_ring) (f i))
          ==> integral_element (integer_ring,complex_ring) (ring_of_int
              complex_ring)
                (vsum(0..n) f)`,
    GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [MESON_TAC[LE_REFL];
      ASM_MESON_TAC[QHB_IE_CLAUSES; LE_REFL; ARITH_RULE `i <= n ==> i <= SUC
          n`]]) in
  let QHB_SBP = prove
   (`!(u:complex) (f:num->complex) n.
          (Cx(&1) - u) * vsum(0..n) (\r. u pow r * f r) =
          f 0 - u pow (n + 1) * f(n + 1) +
          u * vsum(0..n) (\r. u pow r * (f(r + 1) - f r))`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
      FIRST_X_ASSUM MP_TAC THEN
      REWRITE_TAC[ADD1; COMPLEX_POW_ADD; GSYM ADD_ASSOC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING]) in
  let QHB_GEOM0 = prove
   (`!(u:complex) N. u pow N = Cx(&1) /\ ~(u = Cx(&1)) /\ ~(N = 0)
          ==> vsum(0..N-1) (\r. u pow r) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`u:complex`; `N - 1`] VSUM_GP_BASIC) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> SUC(N - 1) = N`] THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
    ASM_MESON_TAC[]) in
  let QHB_SBP_ROOT = prove
   (`!(u:complex) N (f:num->complex). u pow N = Cx(&1) /\ ~(N = 0)
          ==> (Cx(&1) - u) * vsum(0..N-1) (\r. u pow r * f r) =
              f 0 - f N + u * vsum(0..N-1) (\r. u pow r * (f(r + 1) - f r))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[QHB_SBP] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> N - 1 + 1 = N`] THEN
    CONV_TAC COMPLEX_RING) in
  let QHB_N_FACTOR = prove
   (`!(u:complex) N. u pow N = Cx(&1) /\ ~(u = Cx(&1)) /\ ~(N = 0)
          ==> Cx(&N) = (Cx(&1) - u) * --vsum(0..N-1) (\r. u pow r * Cx(&r))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`u:complex`; `N:num`; `\r:num. Cx(&r)`]
        QHB_SBP_ROOT)) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD;
      COMPLEX_RING `!x. (x + Cx(&1)) - x = Cx(&1)`; COMPLEX_MUL_RID] THEN
    ASM_SIMP_TAC[QHB_GEOM0] THEN CONV_TAC COMPLEX_RING) in
  let QHB_KEY = prove
   (`!(u:complex) N. u pow N = Cx(&1) /\ ~(u = Cx(&1)) /\ ~(N = 0)
          ==> (Cx(&1) - u) pow 3 *
              vsum(0..N-1) (\r. u pow r * (Cx(&r) * (Cx(&2) * Cx(&r) - Cx(&N)) *
                                           (Cx(&r) - Cx(&N)))) =
              --(Cx(&6) * Cx(&N) * u * (Cx(&1) + u))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `vsum(0..N-1) (\r. (u:complex) pow r) = Cx(&0)` ASSUME_TAC
        THENL
     [ASM_MESON_TAC[QHB_GEOM0]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`u:complex`; `N:num`;
      `\r:num. Cx(&r) * (Cx(&2) * Cx(&r) - Cx(&N)) * (Cx(&r) - Cx(&N))`]
          QHB_SBP_ROOT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`u:complex`; `N:num`;
      `\r:num. Cx(&6) * Cx(&r) pow 2 + Cx(&6) * Cx(&r) + Cx(&2) -
               Cx(&6) * Cx(&N) * Cx(&r) - Cx(&3) * Cx(&N) + Cx(&N) pow 2`]
                   QHB_SBP_ROOT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`u:complex`; `N:num`;
      `\r:num. Cx(&12) * Cx(&r) + Cx(&12) - Cx(&6) * Cx(&N)`] QHB_SBP_ROOT))
          THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
    REWRITE_TAC[COMPLEX_RING
     `!x. (x + Cx(&1)) * (Cx(&2) * (x + Cx(&1)) - Cx(&N)) * ((x + Cx(&1)) -
         Cx(&N)) -
          x * (Cx(&2) * x - Cx(&N)) * (x - Cx(&N)) =
          Cx(&6) * x pow 2 + Cx(&6) * x + Cx(&2) -
          Cx(&6) * Cx(&N) * x - Cx(&3) * Cx(&N) + Cx(&N) pow 2`] THEN
    REWRITE_TAC[COMPLEX_RING
     `!x. (Cx(&6) * (x + Cx(&1)) pow 2 + Cx(&6) * (x + Cx(&1)) + Cx(&2) -
           Cx(&6) * Cx(&N) * (x + Cx(&1)) - Cx(&3) * Cx(&N) + Cx(&N) pow 2) -
          (Cx(&6) * x pow 2 + Cx(&6) * x + Cx(&2) -
           Cx(&6) * Cx(&N) * x - Cx(&3) * Cx(&N) + Cx(&N) pow 2) =
          Cx(&12) * x + Cx(&12) - Cx(&6) * Cx(&N)`] THEN
    REWRITE_TAC[COMPLEX_RING
     `!x. (Cx(&12) * (x + Cx(&1)) + Cx(&12) - Cx(&6) * Cx(&N)) -
          (Cx(&12) * x + Cx(&12) - Cx(&6) * Cx(&N)) = Cx(&12)`] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING) in
  let QHB_W_POW = prove
   (`!N j. cexp(--(Cx(&2) * Cx pi * ii * Cx(&1 / &N))) pow j =
           cexp(--(Cx(&2) * Cx pi * ii * Cx(&j / &N)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; CX_MUL; REAL_MUL_LID] THEN CONV_TAC COMPLEX_RING) in
  let QHB_W_EQ_1 = prove
   (`!N j. ~(N = 0)
           ==> (cexp(--(Cx(&2) * Cx pi * ii * Cx(&1 / &N))) pow j = Cx(&1) <=>
                N divides j)`,
    SIMP_TAC[QHB_W_POW; CEXP_NEG; COMPLEX_INV_EQ_1; COMPLEX_ROOT_UNITY_EQ_1]) in
  let QHB_B3_RN = prove
   (`!N r. ~(N = 0)
           ==> Cx(bernoulli 3 (&r / &N)) =
               inv(Cx(&2) * Cx(&N) pow 3) *
               (Cx(&r) * (Cx(&2) * Cx(&r) - Cx(&N)) * (Cx(&r) - Cx(&N)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `bernoulli 3 (&r / &N) =
                  inv(&2 * &N pow 3) * (&r * (&2 * &r - &N) * (&r - &N))`
    SUBST1_TAC THENL
     [CONV_TAC(LAND_CONV BERNOULLI_CONV) THEN
      UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      REWRITE_TAC[CX_MUL; CX_INV; CX_SUB; CX_POW]]) in
  let QHB_CLOSED = prove
   (`!N w. 3 <= N /\ cexp(--(Cx(&2) * Cx pi * ii * Cx(&1 / &N))) = w
           ==> Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 *
               (--((Cx(&2) * Cx pi * ii) pow 3) / (Cx(&(FACT 3)) * Cx(&N)) *
                vsum(0..N-1) (\r. cexp(--(Cx(&2) * Cx pi * ii *
                                         Cx(real_of_int(&r * &1) / &N))) *
                                  Cx(bernoulli 3 (&r / &N)))) =
               w * (Cx(&1) + w) / (Cx(&N) pow 3 * (Cx(&1) - w) pow 3)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(w:complex) pow N = Cx(&1) /\ ~(w = Cx(&1))` STRIP_ASSUME_TAC
        THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[QHB_W_EQ_1; DIVIDES_REFL;
                   MESON[COMPLEX_POW_1] `x = Cx(&1) <=> x pow 1 = Cx(&1)`] THEN
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum(0..N-1) (\r. cexp(--(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int(&r * &1) / &N))) *
                        Cx(bernoulli 3 (&r / &N))) =
      inv(Cx(&2) * Cx(&N) pow 3) *
      vsum(0..N-1) (\r. w pow r * (Cx(&r) * (Cx(&2) * Cx(&r) - Cx(&N)) *
                                   (Cx(&r) - Cx(&N))))`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QHB_B3_RN; INT_MUL_RID; int_of_num_th] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[QHB_W_POW] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:complex`; `N:num`] QHB_KEY) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Cx(&2) * Cx pi * ii = Cx(&0)) /\ ~(Cx(&N) = Cx(&0)) /\
                  ~(Cx(&1) - w = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
                      ARITH_EQ; COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD) in
  let QHB_INTEGRALITY = prove
   (`!N (w:complex). 3 <= N /\ w pow N = Cx(&1) /\ ~(w = Cx(&1)) /\
                     ~(w pow 2 = Cx(&1))
           ==> complex_algebraic_integer
                 (Cx(&N) pow 6 * (w * (Cx(&1) + w) / (Cx(&N) pow 3 * (Cx(&1) -
                     w) pow 3))) /\
               complex_algebraic_integer
                 (Cx(&N) pow 6 * inv(w * (Cx(&1) + w) / (Cx(&N) pow 3 * (Cx(&1)
                     - w) pow 3)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `((w:complex) pow 2) pow N = Cx(&1)` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:complex`; `N:num`] QHB_N_FACTOR) THEN
    MP_TAC(SPECL [`(w:complex) pow 2`; `N:num`] QHB_N_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = --vsum(0..N-1) (\r. (w:complex) pow r * Cx(&r))` THEN
    ABBREV_TAC `d = --vsum(0..N-1) (\r. ((w:complex) pow 2) pow r * Cx(&r))`
        THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. integral_element (integer_ring,complex_ring) (ring_of_int
         complex_ring) z
          ==> integral_element (integer_ring,complex_ring) (ring_of_int
              complex_ring)
                (--vsum(0..N-1) (\r. z pow r * Cx(&r)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 3 (CONJUNCTS QHB_IE_CLAUSES)) THEN
      MATCH_MP_TAC QHB_IE_VSUM THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(el 1 (CONJUNCTS QHB_IE_CLAUSES)) THEN
      ASM_SIMP_TAC[el 4 (CONJUNCTS QHB_IE_CLAUSES)] THEN
      MP_TAC(SPEC `&i:int` QHB_IE_INT) THEN REWRITE_TAC[int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element (integer_ring,complex_ring) (ring_of_int complex_ring) w`
    ASSUME_TAC THENL [ASM_MESON_TAC[QHB_IE_ROOT1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element (integer_ring,complex_ring) (ring_of_int complex_ring) c
         /\
      integral_element (integer_ring,complex_ring) (ring_of_int complex_ring) d`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["c"; "d"] THEN
      ASM_MESON_TAC[el 4 (CONJUNCTS QHB_IE_CLAUSES)];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(w:complex) pow N = Cx(&1)` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&1) + w = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((w:complex) pow 2 = Cx(&1))` THEN
      REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0)) /\ ~(Cx(&1) - w = Cx(&0))`
        STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; COMPLEX_SUB_0] THEN
         ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:complex) * w pow (N - 1) = Cx(&1)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 complex_pow)] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> SUC(N - 1) = N`];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC QHB_CAI_OF_IE THENL
     [SUBGOAL_THEN `Cx(&N) pow 6 * (w * (Cx(&1) + w) /
                    (Cx(&N) pow 3 * (Cx(&1) - w) pow 3)) = c pow 3 * w *
                        (Cx(&1) + w)`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`Cx(&N) = (Cx(&1) - w) * c`; `~(Cx(&1) - w =
           Cx(&0))`;
          `~(Cx(&N) = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC];
      SUBGOAL_THEN `Cx(&N) pow 6 * inv(w * (Cx(&1) + w) /
                    (Cx(&N) pow 3 * (Cx(&1) - w) pow 3)) =
                    Cx(&N) pow 8 * (Cx(&1) - w) pow 4 * d * w pow (N - 1)`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`Cx(&N) = (Cx(&1) - w pow 2) * d`;
          `w * w pow (N - 1) = Cx(&1)`; `~(w = Cx(&0))`; `~(Cx(&1) + w =
              Cx(&0))`;
          `~(Cx(&N) = Cx(&0))`; `~(Cx(&1) - w = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC]] THEN
    REPEAT((MATCH_MP_TAC(el 0 (CONJUNCTS QHB_IE_CLAUSES)) ORELSE
            MATCH_MP_TAC(el 1 (CONJUNCTS QHB_IE_CLAUSES)) ORELSE
            MATCH_MP_TAC(el 2 (CONJUNCTS QHB_IE_CLAUSES)) ORELSE
            MATCH_MP_TAC(el 4 (CONJUNCTS QHB_IE_CLAUSES))) THEN TRY CONJ_TAC)
                THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&N:int` QHB_IE_INT) THEN MP_TAC(SPEC `&1:int` QHB_IE_INT) THEN
    REWRITE_TAC[int_of_num_th] THEN ASM_SMT_TAC[]) in
  prove
   (`!N. 3 <= N
     ==> ?S. zsums (\d. if (d == &1) (mod &N) then inv(Cx(real_of_int d) pow 3)
         else Cx(&0)) S /\
             ~(S = Cx(&0)) /\
             ?a. complex_algebraic_integer
                   (Cx(&N) pow a * (Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 * S))
                       /\
                 complex_algebraic_integer
                   (Cx(&N) pow a * inv(Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 *
                       S))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `w = cexp(--(Cx(&2) * Cx pi * ii * Cx(&1 / &N)))` THEN
    SUBGOAL_THEN `(w:complex) pow N = Cx(&1) /\ ~(w = Cx(&1)) /\ ~(w pow 2 =
        Cx(&1))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[QHB_W_EQ_1; DIVIDES_REFL;
                   MESON[COMPLEX_POW_1] `x = Cx(&1) <=> x pow 1 = Cx(&1)`] THEN
      REWRITE_TAC[DIVIDES_ONE] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `--((Cx(&2) * Cx pi * ii) pow 3) / (Cx(&(FACT 3)) * Cx(&N)) *
      vsum(0..N-1) (\r. cexp(--(Cx(&2) * Cx pi * ii *
                               Cx(real_of_int(&r * &1) / &N))) *
                        Cx(bernoulli 3 (&r / &N)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TSUM_INTCAST_POW_INV_EQ_SUM_BERNOULLIFUN THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((w:complex) * (Cx(&1) + w) / (Cx(&N) pow 3 * (Cx(&1) - w) pow 3) =
         Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
         COMPLEX_POW_EQ_0;
                  CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_SUB_0;
                      DE_MORGAN_THM] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[CEXP_NZ];
        DISCH_TAC THEN UNDISCH_TAC `~((w:complex) pow 2 = Cx(&1))` THEN
        REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `w:complex`] QHB_CLOSED) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; COMPLEX_MUL_RZERO]))
         THEN
      ASM_MESON_TAC[];
      EXISTS_TAC `6` THEN MATCH_MP_TAC QHB_INTEGRALITY THEN
          ASM_REWRITE_TAC[]]);;
