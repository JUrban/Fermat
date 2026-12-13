(* ========================================================================= *)
(* The L-function of a cusp form at level N: analytic continuation and the   *)
(* functional equation through the Fricke involution. Trivial character;     *)
(* lam = sqrt N and a(n) is qcoefficient (&1) f n.                           *)
(*                                                                           *)
(* Incomplete Mellin transforms. imagdecay F means that F is continuous on   *)
(* the upper half-plane and |F(iy)| <= B e^(-cy) for y >= 1, for some c > 0; *)
(* decay for large y is enough (IMAGDECAY_EVENTUALLY). Then F(it) t^w is     *)
(* absolutely integrable on [1,inf) (IMAGDECAY_CPOW_INTEGRABLE, using        *)
(* e^(-ct) t^n <= (2n/c)^n e^(-ct/2)), and expanding t^(s-1) = sum (s-1)^m   *)
(* (log t)^m/m! under a dominating function shows that imellin F s, the      *)
(* integral of F(it) t^(s-1) over [1,inf), is entire (IMELLIN_POWER_SERIES,  *)
(* IMELLIN_HOLOMORPHIC).                                                     *)
(*                                                                           *)
(* The completed L-function of a pair.                                       *)
(* hlambda2 k F G s = imellin F s + i^k imellin G (k - s) is entire          *)
(* (HLAMBDA2_HOLOMORPHIC) and satisfies                                      *)
(* hlambda2 k F G s = i^k hlambda2 k G ((-1)^k F) (k - s)                    *)
(* (HLAMBDA2_FUNCTIONAL_EQUATION). If F(i/y) = (iy)^k G(iy), then mapping    *)
(* (0,1] to [1,inf) by t |-> 1/t gives hlambda2 k F G s = integral over      *)
(* [0,inf) of F(it) t^(s-1) wherever the latter converges (HLAMBDA2_MELLIN). *)
(* The level-one hlambda k f is hlambda2 k f f (HLAMBDA_HLAMBDA2).           *)
(*                                                                           *)
(* The Fricke involution. W_N = ring_mat2 (&0) (-- &1) (&N) (&0) = (0 -1; N  *)
(* 0) is an Atkin-Lehner matrix with q = N (ALMAT_FRICKE), and W_N^2 = -N I  *)
(* (the library's FRICKE_MATRIX_SQUARE). The involution is fricke_involution *)
(* N (&k) f = lam^k f|W_N. It maps S_k(Gamma0(N)) to itself, commutes with   *)
(* the T_n for (n,N) = 1 (WFRICKE_CUSP_FORM, HECKE_WFRICKE) and applied      *)
(* twice gives (-1)^k f (WFRICKE_WFRICKE). For a normalized newform, strong  *)
(* multiplicity one gives fricke_involution N (&k) f = eps f with eps^2 =    *)
(* (-1)^k (NEWFORM_WFRICKE).                                                 *)
(*                                                                           *)
(* The L-function at level N. With F(z) = f(z/lam) and                       *)
(* G(z) = fricke_involution N (&k) f (z/lam), F(i/y) = (iy)^k G(iy)          *)
(* (FRICKE_IMAG_INVERSION), and both decay                                   *)
(* (CUSP_FORM_GAMMA0_IMAGDECAY_SCALE). hlambda0 N k f = hlambda2 k F G is    *)
(* entire (LAMBDA0_HOLOMORPHIC). Integrating the q-series termwise           *)
(* (CUSP_FORM_GAMMA0_MELLIN_SCALE) gives, for Re s > k/2 + 1                 *)
(* (LAMBDA0_MELLIN),                                                         *)
(*   hlambda0 N k f s = (lam / 2 pi)^s Gamma(s) L(f,s),                      *)
(* so lfunction0 N k f s = (2 pi/lam)^s Gamma(s)^(-1) hlambda0 N k f s is an *)
(* entire continuation of L(f,s) (LFUNCTION0_HOLOMORPHIC,                    *)
(* LFUNCTION0_LSERIES). The functional equation is                           *)
(* hlambda0 N k f s = i^k hlambda0 N k (fricke_involution N (&k) f) (k - s)  *)
(* (LAMBDA0_FUNCTIONAL_EQUATION). For a normalized newform there is w = 1 or *)
(* -1 with hlambda0 N k f (k - s) = w hlambda0 N k f s for all s; here       *)
(* w = i^k eps (NEWFORM_FUNCTIONAL_EQUATION). There is no newform of level 2 *)
(* and weight 2 (NEWFORM_LEVEL2_WEIGHT2).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 49 theorems of this file are kept.  *)

needs "FLT/mf_eulerlevel.ml";;
needs "FLT/mf_lfunction.ml";;
let mf_lfunlevel_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Functions with exponential decay on the imaginary axis.                   *)
(* ------------------------------------------------------------------------- *)

let imagdecay = new_definition
 `imagdecay (f:complex->complex) <=>
        f continuous_on upper_halfplane /\
        ?B c. &0 < c /\
              !y. &1 <= y ==> norm(f(ii * Cx y)) <= B * exp(--(c * y))`;;

let IMAGDECAY_EVENTUALLY = prove
 (`!f B c Y.
        f continuous_on upper_halfplane /\ &0 < c /\
        (!y. Y <= y ==> norm(f(ii * Cx y)) <= B * exp(--(c * y)))
        ==> imagdecay f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[imagdecay] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\t. (f:complex->complex)(ii * Cx(drop t))`;
                 `interval[lift(&1),lift(max Y (&1))]`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &1 <= drop t}` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_IMAG_AXIS] THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`max (abs B) (D * exp(c * max Y (&1)))`; `c:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `Y <= y` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * exp(--(c * y))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `D:real` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift y` o check (fun th ->
      can (find_term ((=) `D:real`)) (concl th) && is_forall(concl th))) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(D * exp(c * max Y (&1))) * exp(--(c * y))` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + (c * max Y (&1) + --(c * y))` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= c * (m - y) ==> &1 <= &1 + (c * m + --(c * y))`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of f(it) t^w over [1,inf) for any rate of decay.            *)
(* ------------------------------------------------------------------------- *)

let EXP_NEG_SCALE_INTEGRABLE = prove
 (`!b a. &0 < b /\ &0 <= a
         ==> (\t. lift(exp(--(b * drop t)))) absolutely_integrable_on
             {t | a <= drop t}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
  SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFLINE_DROP] THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN CONJ_TAC THENL
   [REWRITE_TAC[DIMINDEX_1] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Cx(&1)`; `b:real`; `Cx(&1)`] MELLIN_EXP_TERM) THEN
  ASM_REWRITE_TAC[RE_CX; REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE o CONJUNCT2) THEN
  MATCH_MP_TAC INTEGRABLE_SPIKE THEN
  EXISTS_TAC `{vec 0:real^1}` THEN REWRITE_TAC[NEGLIGIBLE_SING] THEN
  X_GEN_TAC `t:real^1` THEN
  REWRITE_TAC[IN_DIFF; IN_ELIM_THM; IN_SING; GSYM DROP_EQ; DROP_VEC] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CPOW_CX_POS; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; CEXP_0;
               COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; COMPLEX_NORM_CX] THEN
  REWRITE_TAC[REAL_ABS_EXP]);;

let IMAGDECAY_CPOW_INTEGRABLE = prove
 (`!f w. imagdecay f
         ==> (\t. f(ii * Cx(drop t)) * Cx(drop t) cpow w)
             absolutely_integrable_on {t | &1 <= drop t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[imagdecay] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC))) THEN
  X_CHOOSE_TAC `N:num` (SPEC `Re w` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\t. lift((abs B * (&N / (c / &2)) pow N) *
             exp(--(c / &2 * drop t)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[CLOSED_HALFLINE_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_IMAG_AXIS] THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\t. cexp(w * clog(Cx(drop t)))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; cpow; CX_INJ] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\t. cexp(w * clog(Cx(drop t)))) =
      cexp o (\z. w * z) o (\t. clog(Cx(drop t)))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC) THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP; CONTINUOUS_ON_CLOG_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
    MATCH_MP_TAC EXP_NEG_SCALE_INTEGRABLE THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `norm(Cx(drop t) cpow w) <= drop t pow N` ASSUME_TAC THENL
     [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX;
                   REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN
      SUBGOAL_THEN `exp(Re w * log(drop t)) = drop t rpow (Re w)` SUBST1_TAC
      THENL
       [REWRITE_TAC[rpow] THEN ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> &0 < x`];
        MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(abs B * exp(--(c * drop t))) * drop t pow N` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `B * exp(--(c * drop t))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN
     `exp(--(c * drop t)) =
      exp(--(c / &2 * drop t)) * exp(--(c / &2 * drop t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_RING `(a * b) * c:real = (b * c) * a`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_EXP_NEG_MUL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The incomplete Mellin transform over [1,inf) is entire.                   *)
(* ------------------------------------------------------------------------- *)

let imellin = new_definition
 `imellin f s =
    integral {t | &1 <= drop t}
     (\t. f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1)))`;;

let imcoeff = new_definition
 `imcoeff f m =
    integral {t | &1 <= drop t}
     (\t. f(ii * Cx(drop t)) * clog(Cx(drop t)) pow m / Cx(&(FACT m)))`;;

let IMELLIN_TERM_SUMS = prove
 (`!f s t.
        &1 <= drop t
        ==> ((\m. (s - Cx(&1)) pow m * f(ii * Cx(drop t)) *
                  clog(Cx(drop t)) pow m / Cx(&(FACT m)))
             sums (f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
            (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(Cx(drop t) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[cpow] THEN
  MP_TAC(SPEC `(s - Cx(&1)) * clog(Cx(drop t))` CEXP_CONVERGES) THEN
  DISCH_THEN(MP_TAC o SPEC `f(ii * Cx(drop t)):complex` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; complex_div] THEN CONV_TAC COMPLEX_RING);;

let IMELLIN_TERM_BOUND = prove
 (`!f w t N.
        &1 <= drop t
        ==> sum(0..N)
             (\m. norm(w pow m * f(ii * Cx(drop t)) *
                       clog(Cx(drop t)) pow m / Cx(&(FACT m))))
            <= norm(f(ii * Cx(drop t)) * Cx(drop t) cpow Cx(norm w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CPOW_CX_POS; GSYM CX_LOG] THEN
  SUBGOAL_THEN `&0 <= log(drop t)` MP_TAC THENL
   [ASM_SIMP_TAC[LOG_POS]; ALL_TAC] THEN
  SPEC_TAC(`log(drop t)`,`l:real`) THEN
  SPEC_TAC(`f(ii * Cx(drop t)):complex`,`z:complex`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_DIV;
              COMPLEX_NORM_CX; REAL_ABS_NUM; NORM_CEXP; RE_MUL_CX; RE_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= l ==> abs l = l`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(0..N) (\m. norm(z:complex) * ((norm(w:complex) * l) pow m /
                                      &(FACT m)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC EXP_PARTIAL_SUM_LE THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]]);;

let IMELLIN_TERM_INTEGRABLE = prove
 (`!f w m.
        imagdecay f
        ==> (\t. w pow m * f(ii * Cx(drop t)) *
                 clog(Cx(drop t)) pow m / Cx(&(FACT m)))
            absolutely_integrable_on {t | &1 <= drop t}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\t. lift(norm(f(ii * Cx(drop t)) * Cx(drop t) cpow Cx(norm(w:complex))))`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[CLOSED_HALFLINE_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_IMAG_AXIS THEN
      UNDISCH_TAC `imagdecay f` THEN SIMP_TAC[imagdecay];
      ALL_TAC] THEN
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    REWRITE_TAC[CONTINUOUS_ON_CLOG_DROP];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
    MATCH_MP_TAC IMAGDECAY_CPOW_INTEGRABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..m) (\j. norm(w pow j * f(ii * Cx(drop t)) *
                          clog(Cx(drop t)) pow j / Cx(&(FACT j))))` THEN
    ASM_SIMP_TAC[IMELLIN_TERM_BOUND] THEN
    MP_TAC(ISPECL
     [`{m:num}`; `0..m`;
      `\j. norm(w pow j * f(ii * Cx(drop t)) *
                clog(Cx(drop t)) pow j / Cx(&(FACT j)))`]
     SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[SUM_SING; FINITE_NUMSEG; NORM_POS_LE; SING_SUBSET;
                IN_NUMSEG; LE_0; LE_REFL]]);;

let IMELLIN_POWER_SERIES = prove
 (`!f s. imagdecay f
         ==> ((\m. imcoeff f m * (s - Cx(&1)) pow m) sums imellin f s)
             (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\m t. (s - Cx(&1)) pow m * f(ii * Cx(drop t)) *
           clog(Cx(drop t)) pow m / Cx(&(FACT m))`;
    `\t. f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1))`;
    `\t. lift(norm(f(ii * Cx(drop t)) *
                   Cx(drop t) cpow Cx(norm(s - Cx(&1)))))`;
    `{t:real^1 | &1 <= drop t}`; `from 0`]
   SERIES_INTEGRAL_DOMINATED) THEN
  REWRITE_TAC[FROM_0; INTER_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC IMELLIN_TERM_INTEGRABLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
      MATCH_MP_TAC IMAGDECAY_CPOW_INTEGRABLE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IMELLIN_TERM_BOUND THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM FROM_0] THEN
      MATCH_MP_TAC IMELLIN_TERM_SUMS THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[GSYM imellin] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[imcoeff] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `Cx(&1)`; `m:num`]
      IMELLIN_TERM_INTEGRABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SPEC `(s - Cx(&1)) pow m` o
      MATCH_MP INTEGRAL_COMPLEX_LMUL o
      MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

let IMELLIN_HOLOMORPHIC = prove
 (`!f. imagdecay f ==> (imellin f) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(ISPECL [`imcoeff f`; `from 0`; `imellin f`; `Cx(&1)`;
                 `norm(z - Cx(&1)) + &1`] POWER_SERIES_HOLOMORPHIC) THEN
  ASM_SIMP_TAC[IMELLIN_POWER_SERIES] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_BALL; dist] THEN NORM_ARITH_TAC);;

let IMELLIN_CMUL = prove
 (`!f a s. imagdecay f ==> imellin (\z. a * f z) s = a * imellin f s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[imellin; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  ASM_SIMP_TAC[IMAGDECAY_CPOW_INTEGRABLE]);;

let IMELLIN_UHP_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z) ==> imellin f = imellin g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; imellin] THEN
  X_GEN_TAC `s:complex` THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The completed L-function of a pair (f,g) linked by f(i/y) = (iy)^k g(iy). *)
(* ------------------------------------------------------------------------- *)

let hlambda2 = new_definition
 `hlambda2 k f g s = imellin f s + ii pow k * imellin g (Cx(&k) - s)`;;

let HLAMBDA2_HOLOMORPHIC = prove
 (`!k f g. imagdecay f /\ imagdecay g
           ==> (hlambda2 k f g) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hlambda2 k f g =
    \s. imellin f s + ii pow k * (imellin g o (\s. Cx(&k) - s)) s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; hlambda2; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IMELLIN_HOLOMORPHIC; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[IMELLIN_HOLOMORPHIC; SUBSET_UNIV]]);;

let II_NEG_POW_SQUARE = prove
 (`!k. ii pow k * ii pow k * --Cx(&1) pow k = Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN `ii * ii * --Cx(&1) = Cx(&1)` SUBST1_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_POW_ONE]]);;

let HLAMBDA2_FUNCTIONAL_EQUATION = prove
 (`!k f g s.
        imagdecay f
        ==> hlambda2 k f g s =
            ii pow k * hlambda2 k g (\z. --Cx(&1) pow k * f z) (Cx(&k) - s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hlambda2] THEN
  ASM_SIMP_TAC[IMELLIN_CMUL] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&k) - (Cx(&k) - s) = s`] THEN
  MP_TAC(SPEC `k:num` II_NEG_POW_SQUARE) THEN CONV_TAC COMPLEX_RING);;

let HLAMBDA2_UHP_EQ = prove
 (`!k f g f' g'.
        (!z. z IN upper_halfplane ==> f' z = f z) /\
            (!z. z IN upper_halfplane ==> g' z = g z)
        ==> hlambda2 k f' g' = hlambda2 k f g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; hlambda2] THEN
  MP_TAC(ISPECL [`f':complex->complex`; `f:complex->complex`]
    IMELLIN_UHP_EQ) THEN
  MP_TAC(ISPECL [`g':complex->complex`; `g:complex->complex`]
    IMELLIN_UHP_EQ) THEN
  ASM_SIMP_TAC[]);;

let HLAMBDA2_MELLIN = prove
 (`!k f g s.
        imagdecay f /\ imagdecay g /\
        (!y. &0 < y ==> f(ii * Cx(inv y)) = (ii * Cx y) pow k *
          g(ii * Cx y)) /\
        (\t. f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1)))
        absolutely_integrable_on {t | &0 <= drop t}
        ==> hlambda2 k f g s =
            integral {t | &0 <= drop t}
              (\t. f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = \t. f(ii * Cx(drop t)) * Cx(drop t) cpow (s - Cx(&1))` THEN
  SUBGOAL_THEN
   `(G:real^1->complex) absolutely_integrable_on
    {t | &0 < drop t /\ drop t <= &1} /\
    G absolutely_integrable_on {t | &1 <= drop t}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_UNIT_HALFOPEN; LEBESGUE_MEASURABLE_CLOSED;
                 CLOSED_HALFLINE_DROP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral {t | &0 <= drop t} (G:real^1->complex) =
    integral {t | &0 < drop t /\ drop t <= &1} G +
    integral {t | &1 <= drop t} G`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral {t | &0 < drop t} (G:real^1->complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `{vec 0:real^1}` THEN REWRITE_TAC[NEGLIGIBLE_SING] THEN
      REWRITE_TAC[SUBSET; IN_DIFF; IN_UNION; IN_ELIM_THM; IN_SING;
                  GSYM DROP_EQ; DROP_VEC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{t:real^1 | &0 < drop t} =
      {t | &0 < drop t /\ drop t <= &1} UNION {t | &1 <= drop t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_UNION THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{lift(&1)}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING; GSYM DROP_EQ;
                LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `G:real^1->complex` INVERSION_CHANGE_OF_VARIABLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `integral {t | &1 <= drop t}
      (\t. Cx(inv(drop t pow 2)) * G(lift(inv(drop t)))) =
    integral {t | &1 <= drop t}
      (\t. ii pow k *
           (g(ii * Cx(drop t)) * Cx(drop t) cpow (Cx(&k) - s - Cx(&1))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP CPOW_INVERSION th)]) THEN
    REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[hlambda2; imellin] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `Cx(&k) - s - Cx(&1)`]
    IMAGDECAY_CPOW_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ii pow k` o MATCH_MP INTEGRAL_COMPLEX_LMUL o
    MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN MATCH_ACCEPT_TAC COMPLEX_ADD_SYM);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution W_N = (0 -1; N 0) and the normalized image          *)
(* fricke_involution N (&k) f = sqrt(N)^k f|W_N.                             *)
(* ------------------------------------------------------------------------- *)

let ALMAT_FRICKE = prove
 (`!N. almat N N (ring_mat2 (&0) (-- &1) (&N) (&0))`,
  GEN_TAC THEN REWRITE_TAC[ALMAT_MAT2] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE]);;

let FRICKE_DET_POS = prove
 (`!N. ~(N = 0)
  ==> &0 < ring_matrix_det integer_ring(ring_mat2 (&0) (-- &1) (&N) (&0))`,
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LZERO; INT_SUB_LZERO] THEN
  REWRITE_TAC[INT_MUL_LNEG; INT_NEG_NEG; INT_MUL_LID; INT_OF_NUM_LT] THEN
  ARITH_TAC);;

let SLASH_FRICKE = prove
 (`!N k f z. modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f z =
             inv((Cx(&N) * z) pow k) * f(--inv(Cx(&N) * z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th;
              int_neg_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID; CX_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let SLASH_NEG_SCALAR = prove
 (`!k N f z. ~(N = 0)
             ==> modular_slash (&k) (ring_mat2 (--(&N)) (&0) (&0) (--(&N))) f z
                 =
                 inv((--Cx(&N)) pow k) * f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th; int_neg_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID; CX_NEG] THEN
  SUBGOAL_THEN `(--Cx(&N) * z) / --Cx(&N) = z` (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let SLASH_FRICKE_FRICKE = prove
 (`!N k f z. ~(N = 0) /\ z IN upper_halfplane
             ==> modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0))
                 (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f) z =
                 inv((--Cx(&N)) pow k) * f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL; FRICKE_DET_POS] THEN
  ASM_SIMP_TAC[FRICKE_MATRIX_SQUARE; SLASH_NEG_SCALAR]);;

let FRICKE_INVOLUTION_NUM = prove
 (`!k N f. fricke_involution N (&k) f =
     \z. Cx(sqrt(&N)) pow k *
         modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f z`,
  REWRITE_TAC[fricke_involution; COMPLEX_ZPOW_NUM]);;

let SQRT_NUM_SQUARE = prove
 (`!N. Cx(sqrt(&N)) * Cx(sqrt(&N)) = Cx(&N)`,
  GEN_TAC THEN REWRITE_TAC[GSYM CX_MUL; GSYM REAL_POW_2] THEN
  SIMP_TAC[SQRT_POW_2; REAL_POS]);;

let WFRICKE_WFRICKE = prove
 (`!N k f z. ~(N = 0) /\ z IN upper_halfplane
             ==> fricke_involution N (&k) (fricke_involution N (&k) f) z =
                 --Cx(&1) pow k * f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION_NUM; SLASH_CMUL] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[SLASH_FRICKE_FRICKE] THEN
  SUBGOAL_THEN
   `Cx(sqrt(&N)) pow k * Cx(sqrt(&N)) pow k = Cx(&N) pow k /\
    (--Cx(&N)) pow k = --Cx(&1) pow k * Cx(&N) pow k /\
    --Cx(&1) pow k * --Cx(&1) pow k = Cx(&1) /\
    ~(Cx(&N) pow k = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL; SQRT_NUM_SQUARE] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                COMPLEX_RING `--Cx(&1) * Cx(&N) = --Cx(&N)`;
                COMPLEX_POW_ONE; COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

let WFRICKE_UHP_EQ = prove
 (`!N k f g z. ~(N = 0) /\ (!w. w IN upper_halfplane ==> f w = g w) /\
  z IN upper_halfplane
               ==> fricke_involution N (&k) f z =
                   fricke_involution N (&k) g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION_NUM] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[FRICKE_DET_POS]);;

let WFRICKE_CMUL = prove
 (`!N k c f z. fricke_involution N (&k) (\w. c * f w) z =
  c * fricke_involution N (&k) f z`,
  REWRITE_TAC[FRICKE_INVOLUTION_NUM; SLASH_CMUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Cusp forms on the rescaled imaginary axis: decay, q-series and Mellin.    *)
(* ------------------------------------------------------------------------- *)

let TWOPI_DIV_POS = prove
 (`!lam. &0 < lam ==> &0 < &2 * pi / lam`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_SIMP_TAC[REAL_LT_DIV; PI_POS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rescaled pair f(z/sqrt N), fricke_involution N (&k) f (z/sqrt N) and  *)
(* inversion.                                                                *)
(* ------------------------------------------------------------------------- *)

let SQRT_NUM_POS = prove
 (`!N. ~(N = 0) ==> &0 < sqrt(&N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]);;

let FRICKE_IMAG_INVERSION = prove
 (`!N k f y.
        ~(N = 0) /\ &0 < y
        ==> f((ii * Cx(inv y)) / Cx(sqrt(&N))) =
            (ii * Cx y) pow k *
                fricke_involution N (&k) f ((ii * Cx y) / Cx(sqrt(&N)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION_NUM; SLASH_FRICKE] THEN
  REWRITE_TAC[GSYM SQRT_NUM_SQUARE] THEN
  SUBGOAL_THEN `~(Cx(sqrt(&N)) = Cx(&0)) /\ ~(Cx y = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    MP_TAC(SPEC `N:num` SQRT_NUM_POS) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`Cx(sqrt(&N))`,`r:complex`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `--inv((r * r) * (ii * Cx y) / r) = (ii * Cx(inv y)) / r /\
    ((r * r) * (ii * Cx y) / r) pow k = r pow k * (ii * Cx y) pow k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CX_INV] THEN UNDISCH_TAC `~(Cx y = Cx(&0))` THEN
      UNDISCH_TAC `~(r = Cx(&0))` THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(r = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r pow k = Cx(&0)) /\ ~((ii * Cx y) pow k = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; II_NZ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The completed L-function at level N, its continuation and functional      *)
(* equation.                                                                 *)
(* ------------------------------------------------------------------------- *)

let hlambda0 = new_definition
 `hlambda0 N k f =
    hlambda2 k (\z. f(z / Cx(sqrt(&N))))
               (\z. fricke_involution N (&k) f (z / Cx(sqrt(&N))))`;;
the_interface := mf_lfunlevel_saved_interface;;
