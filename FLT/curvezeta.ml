(* ========================================================================= *)
(* Zeta function and L-polynomial of a curve over a finite field.            *)
(*                                                                           *)
(* Main statements: CURVE_FROBENIUS_FIXED_PLACES_MONIC_POLY and              *)
(* CURVE_FROBENIUS_POLY_EVAL_ONE_PIC0. For a curve l over a finite field k   *)
(* with q elements, its base change l' over an algebraically closed k' and a *)
(* Frobenius fr of l', there are a monic integer polynomial P of degree 2g   *)
(* (g the genus) with P(0) = q^g and its complex roots alpha_1, ...,         *)
(* alpha_2g such that for n > 0 the places of l' fixed by the n-th iterate   *)
(* of fr are q^n + 1 - sum_i alpha_i^n in number; any monic integer          *)
(* polynomial whose complex roots count these places in the same way has     *)
(* P(1) = #Pic0, the class number of l over k.                               *)
(*                                                                           *)
(* Route: the genus is unchanged by the base change                          *)
(* (CURVE_FINITE_BASE_CHANGE_GENUS_ALGCLOSED) and P is the reflection of the *)
(* L-polynomial L of CURVE_LPOLYNOMIAL_EXISTS, P_i = L_(2g - i)              *)
(* (C11B_REFLECT, C11B_P_FACTS), so P(1) = L(1) = #Pic0                      *)
(* (C11B_EVAL_ONE_REFLECT, CURVE_LPOLYNOMIAL_EVAL_ONE_PIC0). The fundamental *)
(* theorem of algebra (FTA) factors P over the complex numbers               *)
(* (C11B_LINEAR_TIMES, C11B_MONIC_ROOTS). The fixed places of the iterates   *)
(* are counted by the places of each degree                                  *)
(* (CURVE_FROBENIUS_FIXED_PLACES_COUNT); the recursion of the numbers of     *)
(* effective divisors (CURVE_EFFECTIVE_DIVISORS_COUNT_RECURSION) and the     *)
(* series identity of L (C11B_SERIES_LINK, with C11A_SERIES_COEFF, a local   *)
(* copy of the one of curveclassnumber.ml) turn these counts into the power  *)
(* sums of the roots (C11B_COEFF_MATCH, C11B_COUNT_LINK,                     *)
(* C11B_COUNT_ALGEBRA), by Newton's identities for the coefficients of the   *)
(* products of the 1 - alpha_i z (CURVE_ZETA_NEWTON_MUL_LINEAR,              *)
(* CURVE_ZETA_NEWTON_PRODUCT, CURVE_ZETA_PRODUCT_COEFFS, C11B_LD_UNIQUE);    *)
(* all of this is CURVE_ZETA_FROBENIUS_POLY_PIC0. For the second statement,  *)
(* equal power sums give equal products of the 1 - alpha_i z                 *)
(* (C12B_POWER_SUMS_PROD), and z = 1 gives P(1) (C12B_EVAL_ONE_CX).          *)
(*                                                                           *)
(* No new constants. The file needs Multivariate/cauchy.ml (FTA) and         *)
(* FLT/curvefinitefield.ml, FLT/curvefrobfixed.ml,                           *)
(* FLT/curvefinitegenus.ml and FLT/curveclassnumber.ml.                      *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "FLT/curvefinitefield.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/curvefinitegenus.ml";;
needs "FLT/curveclassnumber.ml";;

(* ------------------------------------------------------------------------- *)
(* The Frobenius polynomial of a curve over a finite field                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZETA_NEWTON_MUL_LINEAR =
  let C11B_SHIFT_SUM = prove
   (`!(beta:complex) (f:num->complex) m.
       vsum (1..m+1) (\r. beta pow r * f((m + 1) - r)) =
       beta * (f m + vsum (1..m) (\r. beta pow r * f(m - r)))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `1..m+1 = (0 + 1)..(m + 1)` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_OFFSET; ARITH_RULE `(m + 1) - (i + 1) = m - i`] THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
    REWRITE_TAC[ADD_CLAUSES; COMPLEX_POW_ADD; COMPLEX_POW_1; SUB_0; complex_pow;
                COMPLEX_MUL_LID] THEN
    SIMP_TAC[COMPLEX_ADD_LDISTRIB; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING) in
  let SPLIT = prove
   (`!g:num->complex m. vsum(1..m+1) g = vsum(1..m) g + g(m + 1)`,
    SIMP_TAC[VSUM_CLAUSES_RIGHT; ARITH_RULE `0 < m + 1 /\ 1 <= m + 1`;
             ADD_SUB]) in
  prove
 (`!(f:num->complex) p beta.
     (!n. Cx(&n) * f n = vsum (1..n) (\r. p r * f(n - r)))
     ==> !n. Cx(&n) * (f n - (if n = 0 then Cx(&0) else beta * f(n - 1))) =
             vsum (1..n)
              (\r. (p r - beta pow r) *
                   (f(n - r) -
                    (if n - r = 0 then Cx(&0) else beta * f((n - r) - 1))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0;
                    COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. n = m + 1` (X_CHOOSE_THEN `m:num` SUBST1_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `m + 1`) THEN FIRST_ASSUM(MP_TAC o SPEC `m:num`)
    THEN
  MP_TAC(SPECL [`beta:complex`; `f:num->complex`; `m:num`] C11B_SHIFT_SUM) THEN
  REWRITE_TAC[SPLIT; ADD_SUB; SUB_REFL; ARITH_RULE `~(m + 1 = 0)`] THEN
  SUBGOAL_THEN
   `vsum (1..m)
     (\r. (p r - beta pow r) *
          (f((m + 1) - r) -
           (if (m + 1) - r = 0 then Cx(&0)
            else beta * f(((m + 1) - r) - 1)))) =
    vsum (1..m) (\r. p r * f((m + 1) - r)) -
    beta * vsum (1..m) (\r. p r * f(m - r)) -
    vsum (1..m) (\r. beta pow r * f((m + 1) - r)) +
    beta * vsum (1..m) (\r. beta pow r * f(m - r))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_SUB; GSYM VSUM_ADD; GSYM VSUM_COMPLEX_LMUL;
             FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE
     `1 <= r /\ r <= m ==> ~((m + 1) - r = 0) /\ ((m + 1) - r) - 1 = m - r`]
       THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let CURVE_ZETA_NEWTON_PRODUCT = prove
 (`!(alpha:num->complex) (C:num->num->complex).
     (!n. C 0 n = if n = 0 then Cx(&1) else Cx(&0)) /\
     (!m n. C (SUC m) n =
            C m n - (if n = 0 then Cx(&0) else alpha(SUC m) * C m (n - 1)))
     ==> (!m. C m 0 = Cx(&1)) /\
         (!m n. m < n ==> C m n = Cx(&0)) /\
         (!m n. Cx(&n) * C m n =
                vsum (1..n) (\r. --vsum (1..m) (\i. alpha i pow r) *
                                 C m (n - r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[COMPLEX_SUB_RZERO];
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
      SUBGOAL_THEN `(C:num->num->complex) m n = Cx(&0) /\ C m (n - 1) = Cx(&0)`
       (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        CONV_TAC COMPLEX_RING]];
    INDUCT_TAC THENL
     [X_GEN_TAC `n:num` THEN
      REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0;
                  COMPLEX_NEG_0; COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      MP_TAC(ISPECL [`(C:num->num->complex) m`;
                     `\r. --vsum (1..m) (\i. (alpha:num->complex) i pow r)`;
                     `(alpha:num->complex)(SUC m)`]
                       CURVE_ZETA_NEWTON_MUL_LINEAR) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`;
               COMPLEX_NEG_ADD; complex_sub]]]);;

let CURVE_ZETA_PRODUCT_COEFFS = prove
 (`!(alpha:num->complex) (C:num->num->complex).
     (!n. C 0 n = if n = 0 then Cx(&1) else Cx(&0)) /\
     (!m n. C (SUC m) n =
            C m n - (if n = 0 then Cx(&0) else alpha(SUC m) * C m (n - 1))) /\
     (!m n. m < n ==> C m n = Cx(&0))
     ==> !m z. vsum (0..m) (\n. C m n * z pow n) =
               cproduct (1..m) (\i. Cx(&1) - alpha i * z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0")
   (CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "dg"))) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ;
                    complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN
   `vsum (0..SUC m) (\n. (C:num->num->complex) m n * z pow n) =
    vsum (0..m) (\n. C m n * z pow n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
    USE_THEN "dg" (fun th -> REWRITE_TAC[MATCH_MP th (ARITH_RULE `m < SUC m`)])
      THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..SUC m)
     (\n. (if n = 0 then Cx(&0)
           else (alpha:num->complex)(SUC m) * (C:num->num->complex) m (n - 1)) *
          z pow n) =
    alpha(SUC m) * z * vsum (0..m) (\n. C m n * z pow n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP VSUM_CLAUSES_LEFT (SPEC `SUC m` LE_0)] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[ADD1; VSUM_OFFSET] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_1]
      THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
  ASM_REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  CONV_TAC COMPLEX_RING);;

let CURVE_ZETA_FROBENIUS_POLY_PIC0 =
  let C11B_LINEAR_TIMES = prove
   (`!(a:complex) (b:num->complex) n z.
       (z - a) * vsum (0..n) (\i. b i * z pow i) =
       vsum (0..SUC n)
        (\i. ((if i = 0 then Cx(&0) else b(i - 1)) -
              a * (if i <= n then b i else Cx(&0))) * z pow i)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
    BINOP_TAC THENL
     [REWRITE_TAC[MATCH_MP VSUM_CLAUSES_LEFT (SPEC `SUC n` LE_0)] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      REWRITE_TAC[ADD1; VSUM_OFFSET] THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; COMPLEX_POW_ADD;
                  COMPLEX_POW_1] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `~(SUC n <= n)`] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]) in
  let C11B_MONIC_ROOTS = prove
   (`!n (c:num->complex).
       c n = Cx(&1)
       ==> ?alpha:num->complex.
             !z. vsum (0..n) (\i. c i * z pow i) = cproduct (1..n) (\i. z -
               alpha i)`,
    INDUCT_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `\i:num. Cx(&0)` THEN
      ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ;
                      complex_pow; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:num->complex`; `SUC n`] FTA) THEN ANTS_TAC THENL
     [DISJ2_TAC THEN DISCH_THEN(MP_TAC o SPEC `SUC n`) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        ARITH_TAC;
      DISCH_THEN(X_CHOOSE_TAC `a:complex`)] THEN
    MP_TAC(ISPECL [`a:complex`; `c:num->complex`; `SUC n`]
      COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT) THEN
    ASM_REWRITE_TAC[SUC_SUB1] THEN DISCH_THEN(X_CHOOSE_TAC `b:num->complex`)
      THEN
    SUBGOAL_THEN `(b:num->complex) n = Cx(&1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`SUC n`;
        `\i. (c:num->complex) i -
             ((if i = 0 then Cx(&0) else b(i - 1)) -
              a * (if i <= n then b i else Cx(&0)))`] COMPLEX_POLYFUN_EQ_0) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC
        THENL
       [X_GEN_TAC `z:complex` THEN FIRST_ASSUM(MP_TAC o SPEC `z:complex`) THEN
        REWRITE_TAC[C11B_LINEAR_TIMES] THEN REWRITE_TAC[COMPLEX_SUB_RDISTRIB]
          THEN
        SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN CONV_TAC COMPLEX_RING;
        DISCH_THEN(MP_TAC o SPEC `SUC n`) THEN
        ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; NOT_SUC; SUC_SUB1;
                        ARITH_RULE `~(SUC n <= n)`] THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:num->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `beta:num->complex`) THEN
    EXISTS_TAC `\i. if i = SUC n then a else (beta:num->complex) i` THEN
    X_GEN_TAC `z:complex` THEN
    ASM_REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    SUBGOAL_THEN
     `cproduct (1..n) (\i. z - (if i = SUC n then a else (beta:num->complex) i))
       =
      cproduct (1..n) (\i. z - beta i)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN
      SIMP_TAC[IN_NUMSEG; ARITH_RULE `i <= n ==> ~(i = SUC n)`];
      CONV_TAC COMPLEX_RING]) in
  let C11B_P_FACTS = prove
   (`!(L:(1->num)->int) (P:(1->num)->int) q g.
       ring_polynomial integer_ring L /\
       poly_deg integer_ring L <= 2 * g /\
       coeff 0 L = &1 /\
       (!i. i <= 2 * g
            ==> coeff (2 * g - i) L * (&q:int) pow i = &q pow g * coeff i L) /\
       (!i. coeff i P = if i <= 2 * g then coeff (2 * g - i) L else &0)
       ==> ring_polynomial integer_ring P /\ monic integer_ring P /\
           poly_deg integer_ring P = 2 * g /\ coeff 0 P = &q pow g`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sym")
     (LABEL_TAC "pdef"))))) THEN
    SUBGOAL_THEN `!d. ~(coeff d (P:(1->num)->int) = &0) ==> d <= 2 * g`
     ASSUME_TAC THENL
     [X_GEN_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_polynomial integer_ring (P:(1->num)->int)` ASSUME_TAC
    THENL
     [REWRITE_TAC[RING_POLYNOMIAL_COEFF; INTEGER_RING; IN_UNIV] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..2 * g` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coeff (2 * g) (P:(1->num)->int) = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL; SUB_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg integer_ring (P:(1->num)->int) = 2 * g`
     ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ; INTEGER_RING] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `2 * g` THEN
        ASM_REWRITE_TAC[INTEGER_RING; LE_REFL] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "sym" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0; SUB_0; INT_POW; INT_MUL_RID] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[monic; INTEGER_RING; LE_REFL; SUB_REFL; LE_0; SUB_0;
                    INT_MUL_RID]) in
  let C11A_SERIES_COEFF =
      let RPS = prove
       (`!p:(1->num)->int. ring_powerseries integer_ring p`,
        REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; INFINITE] THEN
        REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{one}` THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
        MESON_TAC[one])
      and ONE_EQ = prove
       (`!v:1. v = one <=> T`,
        MESON_TAC[one])
      and RID = RING_RULE
       `ring_mul r (ring_mul r (ring_sub r (ring_1 r) a)
                              (ring_sub r (ring_1 r) (ring_mul r b a))) (c:A) =
        ring_sub r (ring_sub r c (ring_mul r b (ring_mul r a c)))
                 (ring_mul r a (ring_sub r c (ring_mul r b (ring_mul r a c))))`
                   in
      let PCAR = prove
       (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
        REWRITE_TAC[GSYM(CONJUNCT1 POWSER_CLAUSES); IN_ELIM_THM; RPS]) in
      prove
       (`!q (S:(1->num)->int) T L.
            (!d. T d = S(\v. d) - q * (if d = 0 then &0 else S(\v. d - 1))) /\
            poly_mul integer_ring
             (poly_mul integer_ring
               (poly_sub integer_ring (poly_1 integer_ring)
                  (poly_var integer_ring (one:1)))
               (poly_sub integer_ring (poly_1 integer_ring)
                  (poly_mul integer_ring (poly_const integer_ring q)
                     (poly_var integer_ring (one:1)))))
             S = L
            ==> !d. coeff d L = T d - (if d = 0 then &0 else T(d - 1))`,
        REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        REWRITE_TAC[POWSER_CLAUSES] THEN
        SIMP_TAC[RID; PCAR] THEN REWRITE_TAC[GSYM POWSER_CLAUSES] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN GEN_TAC THEN
        SIMP_TAC[COEFF; POWSER_VAR_MUL; POWSER_MUL_CONST; RPS; INTEGER_RING;
                 IN_UNIV] THEN
        REWRITE_TAC[poly_sub; INTEGER_RING_SUB; INTEGER_RING] THEN
        REWRITE_TAC[monomial_divides; monomial_div; monomial_var; ONE_EQ] THEN
        ASM_REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`] THEN
        REWRITE_TAC[COND_SWAP]) in
  let C11B_REFLECT = prove
   (`!(c:num->complex) (alpha:num->complex) n.
       c n = Cx(&1) /\
       (!z. vsum (0..n) (\i. c i * z pow i) = cproduct (1..n) (\i. z - alpha i))
       ==> !z. vsum (0..n) (\i. c(n - i) * z pow i) =
               cproduct (1..n) (\i. Cx(&1) - alpha i * z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                      CPRODUCT_CONST_NUMSEG; COMPLEX_POW_ONE] THEN
      REWRITE_TAC[MATCH_MP VSUM_CLAUSES_LEFT (SPEC `n:num` LE_0); SUB_0;
                  ADD_CLAUSES; complex_pow] THEN
      SUBGOAL_THEN
       `vsum (1..n) (\i. (c:num->complex)(n - i) * Cx(&0) pow i) = Cx(&0)`
       SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        REWRITE_TAC[COMPLEX_VEC_0; IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_POW_ZERO; ARITH_RULE `1 <= i ==> ~(i = 0)`;
                     COMPLEX_MUL_RZERO];
        ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv z:complex`) THEN
    DISCH_THEN(MP_TAC o AP_TERM `\w:complex. z pow n * w`) THEN BETA_TAC THEN
    MATCH_MP_TAC(MESON[] `(a:complex) = a' /\ b = b' ==> a = b ==> a' = b'`)
      THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      GEN_REWRITE_TAC RAND_CONV [VSUM_REFLECT] THEN
      REWRITE_TAC[LT; SUB_0] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `n - (n - i) = (i:num)` SUBST1_TAC THENL
       [UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(z:complex) pow n = z pow (n - i) * z pow i` SUBST1_TAC
      THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_INV] THEN
      SUBGOAL_THEN `~((z:complex) pow i = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD];
      MP_TAC(ISPECL [`z:complex`; `1`; `n:num`] CPRODUCT_CONST_NUMSEG) THEN
      REWRITE_TAC[ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[GSYM CPRODUCT_MUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD]) in
  let C11B_COEFF_MATCH = prove
   (`!(L:(1->num)->int) (P:(1->num)->int) (alpha:num->complex)
      (C:num->num->complex) g.
       ring_polynomial integer_ring L /\ poly_deg integer_ring L <= 2 * g /\
       coeff 0 L = &1 /\
       (!i. coeff i P = if i <= 2 * g then coeff (2 * g - i) L else &0) /\
       (!z. vsum (0..2 * g) (\i. Cx(real_of_int(coeff i P)) * z pow i) =
            cproduct (1..2 * g) (\i. z - alpha i)) /\
       (!n. C 0 n = if n = 0 then Cx(&1) else Cx(&0)) /\
       (!m n. C (SUC m) n =
              C m n - (if n = 0 then Cx(&0) else alpha(SUC m) * C m (n - 1)))
       ==> !d. C (2 * g) d = Cx(real_of_int(coeff d L))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pdef")
     (CONJUNCTS_THEN2 (LABEL_TAC "roots") (CONJUNCTS_THEN2 (LABEL_TAC "c0")
     (LABEL_TAC "cs"))))))) THEN
    MP_TAC(SPECL [`alpha:num->complex`; `C:num->num->complex`]
      CURVE_ZETA_NEWTON_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "big") (K ALL_TAC))) THEN
    MP_TAC(SPECL [`alpha:num->complex`; `C:num->num->complex`]
      CURVE_ZETA_PRODUCT_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `2 * g`) THEN
    DISCH_THEN(LABEL_TAC "cpoly") THEN
    MP_TAC(ISPECL [`\i. Cx(real_of_int(coeff i (P:(1->num)->int)))`;
                   `alpha:num->complex`; `2 * g`] C11B_REFLECT) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN USE_THEN "roots" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[LE_REFL; SUB_REFL; int_of_num_th];
      ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(LABEL_TAC "refl") THEN
    SUBGOAL_THEN
     `!i. i <= 2 * g
          ==> C (2 * g) i =
              Cx(real_of_int(coeff (2 * g - i) (P:(1->num)->int)))`
     (LABEL_TAC "low") THENL
     [MP_TAC(ISPECL [`2 * g`;
       `\i. Cx(real_of_int(coeff (2 * g - i) (P:(1->num)->int))) -
            C (2 * g) i`] COMPLEX_POLYFUN_EQ_0) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN BETA_TAC THEN
        SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
        USE_THEN "refl" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "cpoly" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[COMPLEX_SUB_REFL];
        REWRITE_TAC[IN_NUMSEG; LE_0; COMPLEX_SUB_0] THEN MESON_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `d:num` THEN ASM_CASES_TAC `d <= 2 * g` THENL
     [USE_THEN "low" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "pdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[ARITH_RULE `(d:num) <= 2 * g ==> 2 * g - (2 * g - d) = d`;
                   ARITH_RULE `2 * g - (d:num) <= 2 * g`];
      ALL_TAC] THEN
    SUBGOAL_THEN `coeff d (L:(1->num)->int) = &0` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `L:(1->num)->int`; `2 * g`]
        POLY_DEG_LE_COEFF_EQ) THEN
      ASM_REWRITE_TAC[INTEGER_RING] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th] THEN USE_THEN "big" MATCH_MP_TAC THEN
    UNDISCH_TAC `~(d <= 2 * g)` THEN ARITH_TAC) in
  let C11B_LD_UNIQUE = prove
   (`!(f:num->complex) p p'.
       f 0 = Cx(&1) /\
       (!n. Cx(&n) * f n = vsum (1..n) (\r. p r * f(n - r))) /\
       (!n. Cx(&n) * f n = vsum (1..n) (\r. p' r * f(n - r)))
       ==> !r. 1 <= r ==> p r = p' r`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b"))) THEN
    MATCH_MP_TAC num_WF THEN REWRITE_TAC[IMP_IMP] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `n:num`) THEN
    USE_THEN "b" (MP_TAC o SPEC `n:num`) THEN
    SIMP_TAC[VSUM_CLAUSES_RIGHT; ASSUME `1 <= n`;
             ARITH_RULE `1 <= n ==> 0 < n`; SUB_REFL] THEN
    SUBGOAL_THEN
     `vsum(1..n-1) (\r. p r * (f:num->complex)(n - r)) =
      vsum(1..n-1) (\r. p' r * f(n - r))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(f:num->complex) 0 = Cx(&1)`] THEN
    CONV_TAC COMPLEX_RING) in
  let C11B_COUNT_ALGEBRA = prove
   (`!(alpha:num->complex) (C:num->num->complex) m q (A:num->num) (N:num->num)
      (tt:num->complex).
       (!n. n * A n = nsum (1..n) (\r. N r * A(n - r))) /\
       (!n. C 0 n = if n = 0 then Cx(&1) else Cx(&0)) /\
       (!m n. C (SUC m) n =
              C m n - (if n = 0 then Cx(&0) else alpha(SUC m) * C m (n - 1))) /\
       (!d. tt d = Cx(&(A d)) -
                  (if d = 0 then Cx(&0) else Cx(&q) * Cx(&(A(d - 1))))) /\
       (!d. C m d = tt d - (if d = 0 then Cx(&0) else Cx(&1) * tt(d - 1)))
       ==> !r. 1 <= r
               ==> Cx(&(N r)) =
                   Cx(&q pow r + &1) - vsum (1..m) (\i. alpha i pow r)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rec") (CONJUNCTS_THEN2 (LABEL_TAC
      "c0")
     (CONJUNCTS_THEN2 (LABEL_TAC "cs")
     (CONJUNCTS_THEN2 (LABEL_TAC "tdef") (LABEL_TAC "cdef"))))) THEN
    MP_TAC(SPECL [`alpha:num->complex`; `C:num->num->complex`]
      CURVE_ZETA_NEWTON_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "one")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ldc"))) THEN
    MP_TAC(ISPECL [`\n. Cx(&((A:num->num) n))`; `\r. Cx(&((N:num->num) r))`;
                   `Cx(&q)`] CURVE_ZETA_NEWTON_MUL_LINEAR) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN BETA_TAC THEN
      REWRITE_TAC[GSYM CX_MUL; REAL_OF_NUM_MUL] THEN
      USE_THEN "rec" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[GSYM REAL_OF_NUM_MUL; REAL_OF_NUM_SUM; FINITE_NUMSEG;
               GSYM VSUM_CX] THEN
      REWRITE_TAC[CX_MUL];
      ALL_TAC] THEN
    BETA_TAC THEN USE_THEN "tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`tt:num->complex`;
                   `\r. Cx(&((N:num->num) r)) - Cx(&q) pow r`;
                   `Cx(&1)`] CURVE_ZETA_NEWTON_MUL_LINEAR) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN USE_THEN "cdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    REMOVE_THEN "tdef" (K ALL_TAC) THEN REMOVE_THEN "cdef" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`(C:num->num->complex) m`;
                   `\r. (Cx(&((N:num->num) r)) - Cx(&q) pow r) - Cx(&1) pow r`;
                   `\r. --vsum (1..m) (\i. (alpha:num->complex) i pow r)`]
      C11B_LD_UNIQUE) THEN
    BETA_TAC THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `r:num` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `r:num` th)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_ADD; CX_POW; COMPLEX_POW_ONE] THEN
    CONV_TAC COMPLEX_RING) in
  let C11B_COUNT_LINK = prove
   (`!(L:(1->num)->int) (P:(1->num)->int) (alpha:num->complex)
      (A:num->num) (N:num->num) (tv:num->int) q g.
       ring_polynomial integer_ring L /\ poly_deg integer_ring L <= 2 * g /\
       coeff 0 L = &1 /\
       (!i. coeff i P = if i <= 2 * g then coeff (2 * g - i) L else &0) /\
       (!z. vsum (0..2 * g) (\i. Cx(real_of_int(coeff i P)) * z pow i) =
            cproduct (1..2 * g) (\i. z - alpha i)) /\
       (!n. n * A n = nsum (1..n) (\r. N r * A(n - r))) /\
       (!d. tv d = &(A d) - &q * (if d = 0 then &0 else &(A(d - 1)))) /\
       (!d. coeff d L = tv d - (if d = 0 then &0 else tv(d - 1)))
       ==> !r. 1 <= r
               ==> Cx(&(N r)) =
                   Cx(&q pow r + &1) - vsum (1..2 * g) (\i. alpha i pow r)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tdef") (LABEL_TAC "ldef")))))))) THEN
    MP_TAC(ISPECL [`\n. if n = 0 then Cx(&1) else Cx(&0)`;
                   `\(c:num->complex) m n.
                      c n - (if n = 0 then Cx(&0)
                             else (alpha:num->complex)(SUC m) * c(n - 1))`]
      num_RECURSION) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:num->num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`L:(1->num)->int`; `P:(1->num)->int`; `alpha:num->complex`;
                   `C:num->num->complex`; `g:num`] C11B_COEFF_MATCH) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "match") THEN
    MP_TAC(ISPECL [`alpha:num->complex`; `C:num->num->complex`; `2 * g`;
                   `q:num`; `A:num->num`; `N:num->num`;
                   `\d. Cx(real_of_int((tv:num->int) d))`]
      C11B_COUNT_ALGEBRA) THEN
    BETA_TAC THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_ACCEPT_TAC;
        FIRST_ASSUM MATCH_ACCEPT_TAC;
        FIRST_ASSUM MATCH_ACCEPT_TAC;
        X_GEN_TAC `d:num` THEN USE_THEN "tdef" (fun th -> REWRITE_TAC[th]) THEN
        COND_CASES_TAC THEN
        REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
        CONV_TAC COMPLEX_RING;
        X_GEN_TAC `d:num` THEN USE_THEN "match" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "ldef" (fun th -> REWRITE_TAC[th]) THEN
        COND_CASES_TAC THEN
        REWRITE_TAC[int_sub_th; int_of_num_th; CX_SUB] THEN
        CONV_TAC COMPLEX_RING];
      DISCH_THEN ACCEPT_TAC]) in
  let C11B_SERIES_LINK = prove
   (`!(L:(1->num)->int) (P:(1->num)->int) (alpha:num->complex)
      (A:num->num) (N:num->num) q g.
       ring_polynomial integer_ring L /\ poly_deg integer_ring L <= 2 * g /\
       coeff 0 L = &1 /\
       (!i. coeff i P = if i <= 2 * g then coeff (2 * g - i) L else &0) /\
       (!z. vsum (0..2 * g) (\i. Cx(real_of_int(coeff i P)) * z pow i) =
            cproduct (1..2 * g) (\i. z - alpha i)) /\
       (!n. n * A n = nsum (1..n) (\r. N r * A(n - r))) /\
       poly_mul integer_ring
        (poly_mul integer_ring
          (poly_sub integer_ring (poly_1 integer_ring)
             (poly_var integer_ring (one:1)))
          (poly_sub integer_ring (poly_1 integer_ring)
             (poly_mul integer_ring (poly_const integer_ring (&q))
                (poly_var integer_ring (one:1)))))
        (\m:1->num. &(A(m one))) = L
       ==> !r. 1 <= r
               ==> Cx(&(N r)) =
                   Cx(&q pow r + &1) - vsum (1..2 * g) (\i. alpha i pow r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&q:int`; `\m:1->num. (&((A:num->num)(m one)):int)`;
                   `\d. (&((A:num->num) d):int) -
                        &q * (if d = 0 then &0 else &(A(d - 1)))`;
                   `L:(1->num)->int`] C11A_SERIES_COEFF) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(1->num)->int`; `P:(1->num)->int`; `alpha:num->complex`;
                   `A:num->num`; `N:num->num`;
                   `\d. (&((A:num->num) d):int) -
                        &q * (if d = 0 then &0 else &(A(d - 1)))`;
                   `q:num`; `g:num`] C11B_COUNT_LINK) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC]) in
  let C11B_EVAL_ONE_REFLECT =
    let IREFL = INT_OF_REAL_THM SUM_REFLECT in
    prove
   (`!(L:(1->num)->int) (P:(1->num)->int) g.
       ring_polynomial integer_ring L /\ ring_polynomial integer_ring P /\
       poly_deg integer_ring L <= 2 * g /\ poly_deg integer_ring P = 2 * g /\
       (!i. coeff i P = if i <= 2 * g then coeff (2 * g - i) L else &0)
       ==> poly_eval integer_ring P (&1) = poly_eval integer_ring L (&1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!p:(1->num)->int. ring_polynomial integer_ring p
                        ==> p IN ring_carrier (poly_ring integer_ring (:1))`
     ASSUME_TAC THENL
     [SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. ring_pow integer_ring (&1) i = &1` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; INTEGER_RING; INT_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVAL_EXPAND; INTEGER_RING; IN_UNIV; INTEGER_RING_SUM] THEN
    REWRITE_TAC[INT_MUL_RID] THEN
    TRANS_TAC EQ_TRANS `isum (0..2 * g) (\i. coeff (2 * g - i)
      (L:(1->num)->int))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\i. coeff i (L:(1->num)->int)`; `0`; `2 * g`] IREFL) THEN
    REWRITE_TAC[LT; SUB_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `L:(1->num)->int`; `i:num`]
      COEFF_ABOVE_DEG) THEN
    ASM_REWRITE_TAC[INTEGER_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC) in
  prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       algebraic_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k))))
       ==> ?(P:(1->num)->int) (alpha:num->complex).
             ring_polynomial integer_ring P /\ monic integer_ring P /\
             poly_deg integer_ring P = 2 * curve_genus (k',l') h' /\
             coeff 0 P = &(CARD (ring_carrier k)) pow curve_genus (k',l') h' /\
             poly_eval integer_ring P (&1) =
             &(CARD (group_carrier (curve_pic0 (k,l) h))) /\
             (!z. vsum (0..2 * curve_genus (k',l') h')
                       (\i. Cx(real_of_int(coeff i P)) * z pow i) =
                  cproduct (1..2 * curve_genus (k',l') h') (\i. z - alpha i)) /\
             (!n. 0 < n
                  ==> FINITE {w | curve_place (k',l') h' w /\
                                  ITER n (\u. {y | y IN ring_carrier l' /\
                                                   fr y IN u}) w = w} /\
                      Cx(&(CARD {w | curve_place (k',l') h' w /\
                                     ITER n (\u. {y | y IN ring_carrier l' /\
                                                      fr y IN u}) w = w})) =
                      Cx(&(CARD (ring_carrier k)) pow n + &1) -
                      vsum (1..2 * curve_genus (k',l') h') (\i. alpha i pow
                        n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_FROBENIUS_CONSTANTS_ARE_BASE THEN
      MAP_EVERY EXISTS_TAC [`k':C ring`; `l':D ring`; `h':C->D`; `j:B->D`;
                            `fr:D->D`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_genus (k',l') (h':C->D) = curve_genus (k,l) (h:A->B)`
     SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_FINITE_BASE_CHANGE_GENUS_ALGCLOSED THEN
      MAP_EVERY EXISTS_TAC [`j:B->D`; `fr:D->D`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_LPOLYNOMIAL_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:(1->num)->int` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `P = \m:1->num. if m one <= 2 * curve_genus (k,l) (h:A->B)
                     then coeff (2 * curve_genus (k,l) h - m one)
                                (L:(1->num)->int)
                     else &0` THEN
    SUBGOAL_THEN
     `!i. coeff i (P:(1->num)->int) =
          if i <= 2 * curve_genus (k,l) (h:A->B)
          then coeff (2 * curve_genus (k,l) h - i) L else &0`
     ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[COEFF] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:(1->num)->int`; `P:(1->num)->int`;
                   `CARD (ring_carrier (k:A ring))`;
                   `curve_genus (k,l) (h:A->B)`] C11B_P_FACTS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`2 * curve_genus (k,l) (h:A->B)`;
                   `\i. Cx(real_of_int(coeff i (P:(1->num)->int)))`]
      C11B_MONIC_ROOTS) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[LE_REFL; SUB_REFL; int_of_num_th];
      ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(X_CHOOSE_TAC `alpha:num->complex`) THEN
    SUBGOAL_THEN
     `poly_eval integer_ring (P:(1->num)->int) (&1) =
      &(CARD (group_carrier (curve_pic0 (k,l) (h:A->B))))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:(1->num)->int`; `P:(1->num)->int`;
                     `curve_genus (k,l) (h:A->B)`] C11B_EVAL_ONE_REFLECT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC CURVE_LPOLYNOMIAL_EVAL_ONE_PIC0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`P:(1->num)->int`; `alpha:num->complex`] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `fr:D->D`; `n:num`]
      CURVE_FROBENIUS_FIXED_PLACES_COUNT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:(1->num)->int`; `P:(1->num)->int`; `alpha:num->complex`;
      `\n. CARD {d | d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) (h:A->B)
                             w}) /\
                     (!w. &0 <= dest_frag d w) /\
                     curve_divisor_degree (k,l) h d = &n}`;
      `\r. nsum {e:num | e divides r}
                (\e. e * CARD {v | curve_place (k,l) (h:A->B) v /\
                                   curve_place_degree (k,l) h v = e})`;
      `CARD (ring_carrier (k:A ring))`; `curve_genus (k,l) (h:A->B)`]
     C11B_SERIES_LINK) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `m:num` THEN
      MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_COUNT_RECURSION THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `0 < n` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC);;

let CURVE_FROBENIUS_FIXED_PLACES_MONIC_POLY = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
     field_extension (k,l) h /\ field_extension (k',l') h' /\
     field_extension (l,l') j /\
     FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
     curve_over (k,l) h /\ curve_over (k',l') h' /\
     finitely_generated_extension (k,l) h /\
     subfield_generated l'
      (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
     ring_homomorphism (l',l') fr /\
     (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
     algebraic_extension (l',l') fr /\
     (!x. x IN ring_carrier l
          ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k))))
     ==> ?(P:(1->num)->int) (alpha:num->complex).
           ring_polynomial integer_ring P /\ monic integer_ring P /\
           poly_deg integer_ring P = 2 * curve_genus (k',l') h' /\
           coeff 0 P = &(CARD (ring_carrier k)) pow curve_genus (k',l') h' /\
           (!z. vsum (0..2 * curve_genus (k',l') h')
                     (\i. Cx(real_of_int(coeff i P)) * z pow i) =
                cproduct (1..2 * curve_genus (k',l') h') (\i. z - alpha i)) /\
           (!n. 0 < n
                ==> FINITE {w | curve_place (k',l') h' w /\
                                ITER n (\u. {y | y IN ring_carrier l' /\
                                                 fr y IN u}) w = w} /\
                    Cx(&(CARD {w | curve_place (k',l') h' w /\
                                   ITER n (\u. {y | y IN ring_carrier l' /\
                                                    fr y IN u}) w = w})) =
                    Cx(&(CARD (ring_carrier k)) pow n + &1) -
                    vsum (1..2 * curve_genus (k',l') h') (\i. alpha i pow n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_ZETA_FROBENIUS_POLY_PIC0) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The class number from the Frobenius polynomial                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_POLY_EVAL_ONE_PIC0 =
  let C12B_POWER_SUMS_PROD = prove
   (`!(alpha:num->complex) (beta:num->complex) m m'.
       (!r. 1 <= r
            ==> vsum (1..m) (\i. alpha i pow r) =
                vsum (1..m') (\i. beta i pow r))
       ==> !z. cproduct (1..m) (\i. Cx(&1) - alpha i * z) =
               cproduct (1..m') (\i. Cx(&1) - beta i * z)`,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ps") THEN
    MP_TAC(ISPECL [`\n. if n = 0 then Cx(&1) else Cx(&0)`;
                   `\(c:num->complex) m n.
                      c n - (if n = 0 then Cx(&0)
                             else (alpha:num->complex)(SUC m) * c(n - 1))`]
      num_RECURSION) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:num->num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\n. if n = 0 then Cx(&1) else Cx(&0)`;
                   `\(c:num->complex) m n.
                      c n - (if n = 0 then Cx(&0)
                             else (beta:num->complex)(SUC m) * c(n - 1))`]
      num_RECURSION) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:num->num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`alpha:num->complex`; `C:num->num->complex`]
      CURVE_ZETA_NEWTON_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
     (CONJUNCTS_THEN2 (LABEL_TAC "cz") (LABEL_TAC "cn"))) THEN
    MP_TAC(ISPECL [`beta:num->complex`; `D:num->num->complex`]
      CURVE_ZETA_NEWTON_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
     (CONJUNCTS_THEN2 (LABEL_TAC "dz") (LABEL_TAC "dn"))) THEN
    X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL [`alpha:num->complex`; `C:num->num->complex`]
      CURVE_ZETA_PRODUCT_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`beta:num->complex`; `D:num->num->complex`]
      CURVE_ZETA_PRODUCT_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN `!n. (C:num->num->complex) m n = (D:num->num->complex) m' n`
     (LABEL_TAC "eq") THENL
     [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(LABEL_TAC "ih") THEN
      ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `Cx(&n) * (C:num->num->complex) m n =
        Cx(&n) * (D:num->num->complex) m' n`
       MP_TAC THENL
       [USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "dn" (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
        BETA_TAC THEN BINOP_TAC THENL
         [AP_TERM_TAC THEN USE_THEN "ps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "ih" MATCH_MP_TAC THEN ASM_ARITH_TAC];
        ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_OF_NUM_EQ]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..m+m') (\n. (C:num->num->complex) m n * z pow n)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC]
        THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(C:num->num->complex) m n = Cx(&0)` SUBST1_TAC THENL
       [USE_THEN "cz" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC]
        THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(D:num->num->complex) m' n = Cx(&0)` SUBST1_TAC THENL
       [USE_THEN "dz" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]]) in
  let C12B_EVAL_ONE_CX = prove
   (`!p:(1->num)->int.
       ring_polynomial integer_ring p
       ==> Cx(real_of_int(poly_eval integer_ring p (&1))) =
           vsum (0..poly_deg integer_ring p)
                (\i. Cx(real_of_int(coeff i p)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i. ring_pow integer_ring (&1) i = &1` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; INTEGER_RING; INT_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(1->num)->int) IN ring_carrier (poly_ring integer_ring
      (:1))`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVAL_EXPAND; INTEGER_RING; IN_UNIV; INTEGER_RING_SUM] THEN
    REWRITE_TAC[INT_MUL_RID; int_isum; VSUM_CX]) in
  prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr (P:(1->num)->int)
     (alpha:num->complex).
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       algebraic_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       ring_polynomial integer_ring P /\ monic integer_ring P /\
       (!z. vsum (0..poly_deg integer_ring P)
                 (\i. Cx(real_of_int(coeff i P)) * z pow i) =
            cproduct (1..poly_deg integer_ring P) (\i. z - alpha i)) /\
       (!n. 0 < n
            ==> Cx(&(CARD {w | curve_place (k',l') h' w /\
                               ITER n (\u. {y | y IN ring_carrier l' /\
                                                fr y IN u}) w = w})) =
                Cx(&(CARD (ring_carrier k)) pow n + &1) -
                vsum (1..poly_deg integer_ring P) (\i. alpha i pow n))
       ==> poly_eval integer_ring P (&1) =
           (&(CARD (group_carrier (curve_pic0 (k,l) h))):int)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      LABEL_TAC "cnt" (last (CONJUNCTS th)) THEN
      LABEL_TAC "fac" (last (butlast (CONJUNCTS th)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `fr:D->D`]
      CURVE_ZETA_FROBENIUS_POLY_PIC0) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->int`
     (X_CHOOSE_THEN `beta:num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qev")
     (CONJUNCTS_THEN2 (LABEL_TAC "qfac") (LABEL_TAC "qcnt"))))))))) THEN
    SUBGOAL_THEN
     `!r. 1 <= r
          ==> vsum (1..poly_deg integer_ring (P:(1->num)->int))
                   (\i. (alpha:num->complex) i pow r) =
              vsum (1..2 * curve_genus (k',l') (h':C->D))
                   (\i. (beta:num->complex) i pow r)`
     (LABEL_TAC "ps") THENL
     [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      USE_THEN "cnt" (MP_TAC o SPEC `r:num`) THEN
      USE_THEN "qcnt" (MP_TAC o SPEC `r:num`) THEN
      SUBGOAL_THEN `0 < r` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "ps" (MP_TAC o SPEC `Cx(&1)` o MATCH_MP C12B_POWER_SUMS_PROD) THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN
    USE_THEN "fac" (MP_TAC o SPEC `Cx(&1)`) THEN
    USE_THEN "qfac" (MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPEC `Q:(1->num)->int` C12B_EVAL_ONE_CX) THEN
    MP_TAC(ISPEC `P:(1->num)->int` C12B_EVAL_ONE_CX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "qev" SUBST1_TAC THEN
    REWRITE_TAC[CX_INJ; GSYM int_eq]);;
