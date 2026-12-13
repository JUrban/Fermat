(* ========================================================================= *)
(* Measure lemmas for the convergence arguments of the automorphic forms     *)
(* layer.                                                                    *)
(*                                                                           *)
(* Right translates. RIGHT_INVARIANT_MEASURE_TRANSLATE mirrors               *)
(* LEFT_INVARIANT_MEASURE_TRANSLATE of FLT/haarmeasure.ml: for a             *)
(* right-invariant measure, right_coset G s a is measurable, or of finite    *)
(* measure, exactly when s is, and it has the measure of s.                  *)
(* MEASURE_BIUNION_FINSET_IMAGE_MUL_RIGHT_LT_TOP: a finite union of right    *)
(* translates of a set of finite measure has finite measure.                 *)
(*                                                                           *)
(* Fatou. MEASURE_FATOU is Fatou's lemma for integrable real functions f n   *)
(* that are nonnegative almost everywhere and converge almost everywhere to  *)
(* an integrable h, in the form: for every e > 0, eventually                 *)
(* measure_real_integral m h - e <= measure_real_integral m (f n).           *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE: if 0 <= f n <=  *)
(* g n, f n -> 0 and g n -> h almost everywhere, and for every e > 0         *)
(* eventually the integral of g n is at most that of h plus e, then the      *)
(* integrals of f n tend to 0. It is the sequential form, with integrable    *)
(* real functions.                                                           *)
(*                                                                           *)
(* Dominated convergence. From                                               *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE with g n = 2 h:  *)
(* MEASURE_REAL_DOMINATED_CONVERGENCE (real f n with abs(f n x) <= h x       *)
(* almost everywhere, h and g integrable, f n -> g almost everywhere: the    *)
(* integrals of f n tend to that of g); MEASURE_DOMINATED_CONVERGENCE, the   *)
(* same for real^N, componentwise; HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL,   *)
(* differentiation under the integral in a real^1 parameter t: f t           *)
(* integrable for t near t0, f' integrable, norm(f t x - f t0 x) <= b x *    *)
(* norm(t - t0) with b integrable, and the derivative f' x of t -> f t x at  *)
(* t0, almost everywhere (with f' integrable as a hypothesis).               *)
(*                                                                           *)
(* Averaging. MEASURE_INTEGRAL_NORM_POW2_LE_DENSITY is Jensen's inequality   *)
(* for the squared norm and a probability density p: norm(integral of Cx(p   *)
(* a) * w a) pow 2 <= integral of p a * norm(w a) pow 2. The averaging       *)
(* theorem (its name is too long for this box): for sigma-finite             *)
(* m1 and m2 and such a p on m2, the function x -> norm(u x - integral of    *)
(* Cx(p a) * v x a) pow 2 is integrable on m1, and its integral is at most   *)
(* the integral over a of p a times the integral over x of norm(u x - v x a) *)
(* pow 2. The right-hand side is assumed finite (integrability on            *)
(* prod_measure m1 m2).                                                      *)
(*                                                                           *)
(* The proof steps are indented local lets: dev_fatou_p1, dev_fatou_p2,      *)
(* dev_fatou_p3 and dev_fatou_core in MEASURE_FATOU; dev_c4_l1 to dev_c4_l13 *)
(* in the averaging theorem. Of these dev_c4_l6, dev_c4_l7 and dev_c4_l9     *)
(* (measurability of products of complex functions, of integrable functions, *)
(* and of Cx and lift compositions) are general lemmas.                      *)
(*                                                                           *)
(* Uniform limits. If w is measurable, bounded and 0 outside a set k of      *)
(* finite measure, every Phi t and Phi0 are measurable, Phi0 is bounded on k *)
(* and Phi t tends to Phi0 uniformly on k as t -> 0+, then the integral of   *)
(* Phi t x * Cx(w x) tends to that of Phi0 x * Cx(w x) as t -> 0+:           *)
(* TENDSTO_INTEGRAL_MUL_NHDSGT_OF_TENDSTO_UNIFORMLY_ON_TSUPPORT.             *)
(* Its helpers dev_l51_l1 to dev_l51_l3 (measurability of Phi x * Cx(w x);   *)
(* integrability, with a bound on the integral, of real and complex          *)
(* functions that are bounded on a set of finite measure and 0 off it) are   *)
(* indented local lets.                                                      *)
(*                                                                           *)
(* Averages. EXISTS_DIV_LE_OF_LE_SET_AVERAGE_OF_NONPOS: if psi <= 0 on s is  *)
(* integrable on s, a set of finite nonzero measure, theta > 0, theta *      *)
(* mu(s) <= mu(f) for every measurable f with E SUBSET f SUBSET s, and the   *)
(* set average of psi over s is at least --A, then psi x >= --A / theta for  *)
(* some x in E. Its helpers dev_l40_l1 to dev_l40_l4 are indented local      *)
(* lets.                                                                     *)
(*                                                                           *)
(* Chains of averages. EXISTS_MEM_LE_OF_SET_AVERAGE_CHAIN: iterating         *)
(* EXISTS_DIV_LE_OF_LE_SET_AVERAGE_OF_NONPOS along sets B l p (p in G l, l < *)
(* L) whose overlap with G (l + 1) has at least theta times their measure,   *)
(* and where psi p - kappa is at most the set average of psi over B l p, a   *)
(* point p0 of G 0 with psi p0 >= --A0 gives, for every l <= L, a point p of *)
(* G l with psi p >= --((A0 + l * kappa) / theta^l). Its helper dev_l39_l1   *)
(* is an indented local let.                                                 *)
(*                                                                           *)
(* Gap estimates. SET_INTEGRAL_EXP_MUL_LE_EXP_NEG_MUL_SET_INTEGRAL_OF_GAP:   *)
(* on the real line (real^1, lebesgue_measure), if phi has its maximum at 0, *)
(* drops by gamma > 0 outside norm v <= delta and by at most gamma / 2 on    *)
(* norm v <= rho (0 < rho <= delta), and 0 <= h <= H with exp cm <= h near   *)
(* 0, then for Lambda >= Lambda0 >= 0 the integral of exp(Lambda * phi v) *  *)
(* h v over delta < norm v is at most an explicit constant times             *)
(* exp(--(Lambda * gamma / 2)) times its integral over norm v <= delta. Its  *)
(* helpers dev_l119_l1 to dev_l119_l5 and dev_l119_r1 to dev_l119_r3 (the    *)
(* restriction lemmas of FLT/haarquotient.ml, which this file does not       *)
(* load) are indented local lets.                                            *)
(*                                                                           *)
(* Null sets. VOLUME_SETOF_MVPOLYNOMIAL_EVAL_EQ_ZERO: the zero set of a      *)
(* real polynomial function on real^N that is not identically zero is null   *)
(* for lebesgue_measure.                                                     *)
(*                                                                           *)
(* Characters.                                                               *)
(* AESTRONGLYMEASURABLE_OF_AESTRONGLYMEASURABLE_SUM_SMUL_MONOIDHOM: if a     *)
(* linear combination with nonzero coefficients of distinct complex          *)
(* characters of a group with a Haar measure is almost everywhere strongly   *)
(* measurable, so is each character. The form: second_countable top; a       *)
(* FINITE index set; psi 1 = 1 not needed; injectivity as functions on the   *)
(* carrier; almost everywhere strong measurability written as agreement      *)
(* almost everywhere with a measure_measurable function.                     *)
(*                                                                           *)
(* Change of variables.                                                      *)
(* EXISTS_ISOPEN_INJON_MUL_LINTEGRAL_COMP_LE_IMAGE_OF_DET_FDERIV_NE_ZERO:    *)
(* near a point where f is C^1 with invertible derivative, f is injective on *)
(* an open set s and, for some d > 0, d times the integral of g o f over a   *)
(* measurable t SUBSET s is at most the integral of g >= 0 over IMAGE f t.   *)
(* The form: real^N with Lebesgue measure; C^1 as an onorm-continuous        *)
(* derivative on an open set; the integrals as integrals of absolutely       *)
(* integrable functions.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 16 theorems of this file are kept.   *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarmeasure.ml";;

(* ------------------------------------------------------------------------- *)
(* Fatou's lemma (almost everywhere convergent form) and                     *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE.                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_FATOU =
  let dev_fatou_p1 = prove
   (`!(a:num->real) n.
       (!k. &0 <= a k)
       ==> &0 <= --sup {--a k | n <= k} /\
           --sup {--a k | n <= k} <= a n /\
           --sup {--a k | n <= k} <= --sup {--a k | SUC n <= k} /\
           (!j. n <= j ==> --sup {--a k | n <= k} <= a j)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!n. ~({--(a:num->real) k | n <= k} = {}) /\
                      (!x. x IN {--a k | n <= k} ==> x <= &0)` ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
        MESON_TAC[LE_REFL];
        ASM_REWRITE_TAC[FORALL_IN_GSPEC; REAL_NEG_LE0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. n <= j ==> --sup {--(a:num->real) k | n <= k} <= a j`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ONCE_REWRITE_TAC[REAL_ARITH `--(s:real) <= x <=> --x <= s`] THEN
      MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL
       [EXISTS_TAC `&0:real` THEN ASM_MESON_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LE_REFL] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_NEG_GE0] THEN MATCH_MP_TAC REAL_SUP_LE THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[REAL_LE_NEG2] THEN MATCH_MP_TAC REAL_SUP_LE_SUBSET THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
        MESON_TAC[ARITH_RULE `SUC n <= k ==> n <= k`];
        EXISTS_TAC `&0:real` THEN ASM_MESON_TAC[]]]) in
  let dev_fatou_p2 = prove
   (`!(a:num->real) l.
       (!k. &0 <= a k) /\ (a ---> l) sequentially
       ==> ((\n. --sup {--a k | n <= k}) ---> l) sequentially /\
           (!n. --sup {--a k | n <= k} <= l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
      DISCH_TAC THEN
      UNDISCH_TAC `((a:num->real) ---> l) sequentially` THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `sup {--(a:num->real) k | n <= k} <= e / &2 - l` ASSUME_TAC
        THENL
       [MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL
         [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
          MESON_TAC[LE_REFL];
          REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `k:num` THEN DISCH_TAC
            THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`a:num->real`; `n:num`] dev_fatou_p1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `!s x l e. --s <= x /\ abs(x - l) < e / &2 /\ s <= e / &2 - l
                  ==> abs(--s - l) < e`) THEN
      EXISTS_TAC `(a:num->real) n` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND)
        THEN
      EXISTS_TAC `a:num->real` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `n:num` THEN
      MP_TAC(SPECL [`a:num->real`; `n:num`] dev_fatou_p1) THEN
      ASM_SIMP_TAC[]]) in
  let dev_fatou_p3 = prove
   (`!(m:A measure_space) (f:num->A->real) n.
       (!k. measure_measurable m (lift o f k)) /\
       (!k x. x IN measure_carrier m ==> &0 <= f k x)
       ==> measure_measurable m (lift o (\x. --sup {--f k x | n <= k}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_REAL_NEG THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < sup {--(f:num->A->real) k x | n <= k}}
       =
      UNIONS {{x | x IN measure_carrier m /\ t < --f k x} | n <= k}`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM] THEN X_GEN_TAC `x:A`
       THEN
      ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN
      MP_TAC(ISPECL [`{--(f:num->A->real) k x | n <= k}`; `t:real`]
                    REAL_SUP_LE_EQ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
          MESON_TAC[LE_REFL];
          EXISTS_TAC `&0:real` THEN REWRITE_TAC[FORALL_IN_GSPEC; REAL_NEG_LE0]
            THEN
          ASM_SIMP_TAC[]];
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC; NOT_FORALL_THM; NOT_IMP]];
      MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC COUNTABLE_IMAGE
         THEN
        REWRITE_TAC[COUNTABLE_SUBSET_NUM];
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `k:num` THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) k`]
                      MEASURE_MEASURABLE_REAL_NEG) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[]]]]) in
  let dev_fatou_core = prove
   (`!(m:A measure_space) (f:num->A->real) h e.
       (!n. measure_real_integrable m (f n)) /\
       (!n x. x IN measure_carrier m ==> &0 <= f n x) /\
       measure_real_integrable m h /\
       measure_ae m (\x. ((\n. f n x) ---> h x) sequentially) /\ &0 < e
       ==> eventually (\n. measure_real_integral m h - e <=
                           measure_real_integral m (f n)) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `g = \n (x:A). --sup {--(f:num->A->real) k x | n <= k}` THEN
    SUBGOAL_THEN
     `!n x. x IN measure_carrier m
            ==> &0 <= (g:num->A->real) n x /\ g n x <= f n x /\
                g n x <= g (SUC n) x`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
      MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `n:num`] dev_fatou_p1) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m ((g:num->A->real) n) /\
          measure_real_integral m (g n) <= measure_real_integral m (f n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_POS_MONO THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "g" THEN MATCH_MP_TAC dev_fatou_p3 THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integral m ((g:num->A->real) n) <=
          measure_real_integral m h`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x. ((\n. (f:num->A->real) n x) ---> h x) sequentially` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN BETA_TAC THEN STRIP_TAC THEN
      EXPAND_TAC "g" THEN
      MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `(h:A->real) x`]
                    dev_fatou_p2) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`;
                   `measure_real_integral m (h:A->real)`]
                  MEASURE_MONOTONE_CONVERGENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `g':A->real` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `measure_real_integral m (g':A->real) = measure_real_integral m h`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `g':A->real`]
                    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SUBGOAL_THEN
         `measure_ae m
           (\x. ((\n. (f:num->A->real) n x) ---> h x) sequentially /\
                ((\n. (g:num->A->real) n x) ---> g' x) sequentially)`
        MP_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_AND]; ALL_TAC] THEN
        MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
        X_GEN_TAC `x:A` THEN BETA_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
        EXISTS_TAC `\n. (g:num->A->real) n x` THEN
        ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
        EXPAND_TAC "g" THEN
        MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `(h:A->real) x`]
                      dev_fatou_p2) THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `((\n. measure_real_integral m ((g:num->A->real) n)) --->
       measure_real_integral m (g':A->real)) sequentially` THEN
    ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT2(SPEC `n:num` (ASSUME
     `!n. measure_real_integrable m ((g:num->A->real) n) /\
          measure_real_integral m (g n) <= measure_real_integral m (f n)`)))
            THEN
    REAL_ARITH_TAC) in
  prove
   (`!(m:A measure_space) (f:num->A->real) h.
        (!n. measure_real_integrable m (f n)) /\ (!n. measure_ae m (\x. &0 <= f
          n x)) /\ measure_real_integrable m h /\
        measure_ae m (\x. ((\n. f n x) ---> h x) sequentially)
        ==> !e. &0 < e ==> eventually (\n. measure_real_integral m h - e <=
          measure_real_integral m (f n)) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m (\x. max ((f:num->A->real) n x) (&0)) /\
          measure_real_integral m (\x. max (f n x) (&0)) =
          measure_real_integral m (f n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_AE_EQ THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x. &0 <= (f:num->A->real) n x` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\n (x:A). max ((f:num->A->real) n x)
      (&0)`;
                   `h:A->real`; `e:real`] dev_fatou_core) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\n (x:A). &0 <= (f:num->A->real) n
        x`]
                    MEASURE_AE_COUNTABLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `measure_ae m (\x. (!n. &0 <= (f:num->A->real) n x) /\
                          ((\n. f n x) ---> h x) sequentially)`
      MP_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_AND]; ALL_TAC] THEN
      MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
      X_GEN_TAC `x:A` THEN BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!n. max ((f:num->A->real) n x) (&0) = f n x`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (a:real) ==> max a (&0) = a`];
      SIMP_TAC[]]);;

let TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE =
  prove
   (`!(m:A measure_space) (f:num->A->real) (g:num->A->real) h.
        (!n. measure_real_integrable m (f n)) /\ (!n. measure_real_integrable m
          (g n)) /\ measure_real_integrable m h /\
        (!n. measure_ae m (\x. &0 <= f n x /\ f n x <= g n x)) /\
        measure_ae m (\x. ((\n. f n x) ---> &0) sequentially) /\
        measure_ae m (\x. ((\n. g n x) ---> h x) sequentially) /\
        (!e. &0 < e ==> eventually (\n. measure_real_integral m (g n) <=
          measure_real_integral m h + e) sequentially)
        ==> ((\n. measure_real_integral m (f n)) ---> &0) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. &0 <= measure_real_integral m ((f:num->A->real) n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!a b:real. a = &0 /\ a <= b ==> &0 <= b`) THEN
      EXISTS_TAC `measure_real_integral m (\x:A. &0)` THEN CONJ_TAC THENL
       [REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
      ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x. &0 <= (f:num->A->real) n x /\ f n x <= g n x` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m (\x. (g:num->A->real) n x - f n x) /\
          measure_real_integral m (\x. g n x - f n x) =
          measure_real_integral m (g n) - measure_real_integral m (f n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_SUB THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n (x:A). (g:num->A->real) n x - f n x`; `h:A->real`]
                  MEASURE_FATOU) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
        EXISTS_TAC `\x. &0 <= (f:num->A->real) n x /\ f n x <= g n x` THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `measure_ae m (\x. ((\n. (f:num->A->real) n x) ---> &0) sequentially /\
                            ((\n. (g:num->A->real) n x) ---> h x) sequentially)`
        MP_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_AND]; ALL_TAC] THEN
        MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
        X_GEN_TAC `x:A` THEN BETA_TAC THEN STRIP_TAC THEN
        SUBST1_TAC(REAL_ARITH `(h:A->real) x = h x - &0`) THEN
        MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &3`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &3`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
    EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` (ASSUME
     `!n. &0 <= measure_real_integral m ((f:num->A->real) n)`)) THEN
    UNDISCH_TAC `&0 < e:real` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence and differentiation under measure_integral.         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_DOMINATED_CONVERGENCE = prove
 (`!(m:A measure_space) (f:num->A->real) g h.
     (!n. measure_real_integrable m (f n)) /\ measure_real_integrable m g /\
     measure_real_integrable m h /\
     (!n. measure_ae m (\x. abs(f n x) <= h x)) /\
     measure_ae m (\x. ((\n. f n x) ---> g x) sequentially)
     ==> ((\n. measure_real_integral m (f n)) ---> measure_real_integral m g)
         sequentially`,
  let abs_le = prove
   (`!m (u:A->real). measure_real_integrable m u
       ==> measure_real_integrable m (\x. abs(u x)) /\
           abs(measure_real_integral m u) <=
           measure_real_integral m (\x. abs(u x))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:A. abs(u x))` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `u:A->real`]
           MEASURE_REAL_INTEGRAL_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `!a c:real. a <= c /\ --a <= c ==> abs a <= c`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m (\x:A. (f:num->A->real) n x - g x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) n`; `g:A->real`]
           MEASURE_REAL_INTEGRAL_SUB) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m (\x:A. &2 * h x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `&2:real`]
           MEASURE_REAL_INTEGRAL_LMUL) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_ae m (\x:A. (!n. abs((f:num->A->real) n x) <= h x) /\
                                  ((\n. f n x) ---> g x) sequentially)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x:A. abs((f:num->A->real) n x - g x)`;
                 `\n:num x:A. &2 * (h:A->real) x`; `\x:A. &2 * (h:A->real) x`]
         TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE) THEN
  ASM_SIMP_TAC[abs_le] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. (!n. abs((f:num->A->real) n x) <= h x) /\
                        ((\n. f n x) ---> g x) sequentially` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `abs((g:A->real) x) <= h x` MP_TAC THENL
       [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
        EXISTS_TAC `\n. abs((f:num->A->real) n x)` THEN
        ASM_SIMP_TAC[REALLIM_ABS; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
        REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN ASM_MESON_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC];
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. (!n. abs((f:num->A->real) n x) <= h x) /\
                        ((\n. f n x) ---> g x) sequentially` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[REALLIM_NULL_ABS] THEN
      ONCE_REWRITE_TAC[GSYM REALLIM_NULL] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[REALLIM_CONST];
      REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `0` THEN ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\n. measure_real_integral m (\x:A. abs((f:num->A->real) n x - g x))` THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `0` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) n`; `g:A->real`]
         MEASURE_REAL_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[abs_le]);;

let MEASURE_DOMINATED_CONVERGENCE = prove
 (`!(m:A measure_space) (f:num->A->real^N) g h.
     (!n. measure_integrable m (f n)) /\ measure_integrable m g /\
     measure_real_integrable m h /\
     (!n. measure_ae m (\x. norm(f n x) <= h x)) /\
     measure_ae m (\x. ((\n. f n x) --> g x) sequentially)
     ==> ((\n. measure_integral m (f n)) --> measure_integral m g)
         sequentially`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LIM_COMPONENTWISE_LIFT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x:A. (f:num->A->real^N) n x$i`;
                 `\x:A. (g:A->real^N) x$i`; `h:A->real`]
         MEASURE_REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real^N) n`; `i:num`]
           MEASURE_INTEGRAL_COMPONENT) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. norm((f:num->A->real^N) n x) <= h x` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:num->A->real^N) n x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM];
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. ((\n. (f:num->A->real^N) n x) --> g x) sequentially` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LIM_COMPONENTWISE_LIFT]) THEN
    ASM_SIMP_TAC[]]);;

let HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL = prove
 (`!(m:A measure_space) (f:real^1->A->real^N) f' b t0 r.
     &0 < r /\
     (!t. dist(t,t0) < r ==> measure_integrable m (f t)) /\
     measure_integrable m f' /\ measure_real_integrable m b /\
     measure_ae m (\x. !t. dist(t,t0) < r
                          ==> norm(f t x - f t0 x) <= b x * norm(t - t0)) /\
     measure_ae m (\x. ((\t. f t x) has_vector_derivative f' x) (at t0))
     ==> ((\t. measure_integral m (f t)) has_vector_derivative
          measure_integral m f') (at t0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
  ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
  REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY; IN_UNIV; IN_DELETE; o_DEF] THEN
  X_GEN_TAC `s:num->real^1` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?N. !n. N <= n ==> dist((s:num->real^1) n,t0) < r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[LIM_SEQUENTIALLY]; ALL_TAC] THEN
  MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `N:num` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. measure_integrable m
          (\x:A. inv(drop((s:num->real^1)(i + N) - t0)) %
                 ((f:real^1->A->real^N) (s(i + N)) x - f t0 x)) /\
        measure_integral m
          (\x:A. inv(drop(s(i + N) - t0)) % (f (s(i + N)) x - f t0 x)) =
        inv(drop(s(i + N) - t0)) %
        (measure_integral m (f (s(i + N))) - measure_integral m (f t0))`
  (LABEL_TAC "q") THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `measure_integrable m
                   ((f:real^1->A->real^N) ((s:num->real^1)(i + N))) /\
                  measure_integrable m (f t0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DIST_REFL; LE_ADDR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `(f:real^1->A->real^N) ((s:num->real^1)(i + N))`;
                   `(f:real^1->A->real^N) t0`] MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (f:real^1->A->real^N) ((s:num->real^1)(i + N)) x -
                         f t0 x`;
                   `inv(drop((s:num->real^1)(i + N) - t0))`]
           MEASURE_INTEGRAL_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "q" (fun th ->
    ASSUME_TAC(GEN `i:num` (CONJUNCT1(SPEC `i:num` th))) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(SPEC `i:num` th))]) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\i x:A. inv(drop((s:num->real^1)(i + N) - t0)) %
                          ((f:real^1->A->real^N) (s(i + N)) x - f t0 x)`;
                 `f':A->real^N`; `b:A->real`]
         MEASURE_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. !t. dist(t,t0) < r
                ==> norm((f:real^1->A->real^N) t x - f t0 x) <=
                    b x * norm(t - t0)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(s:num->real^1)(n + N)`) THEN
    ASM_SIMP_TAC[LE_ADDR] THEN REWRITE_TAC[NORM_MUL; REAL_ABS_INV; NORM_1] THEN
    SUBGOAL_THEN `&0 < abs(drop((s:num->real^1)(n + N) - t0))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NORM_1; NORM_POS_LT; VECTOR_SUB_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ];
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. ((\t. (f:real^1->A->real^N) t x) has_vector_derivative
                       f' x) (at t0)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
    ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
    REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY; IN_UNIV; IN_DELETE; o_DEF] THEN
    DISCH_THEN(MP_TAC o SPEC `\n. (s:num->real^1)(n + N)` o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SEQ_OFFSET THEN ASM_REWRITE_TAC[]]);;
