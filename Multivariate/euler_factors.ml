(* ========================================================================= *)
(* Euler factors of degree four and of Rankin-Selberg type, the solutions of *)
(* the Hecke recurrence as geometric sums, and the product of 1 - z y over   *)
(* the n-th roots of unity z.                                                *)
(*                                                                           *)
(*   EULER_FACTOR_4_POLYNOMIAL: the product of the four factors              *)
(*     1 - (al1 or be1) (al2 or be2) x is the polynomial of degree four in x *)
(*     whose coefficients are polynomials in a1 = al1 + be1, d1 = al1 be1,   *)
(*     a2 = al2 + be2, d2 = al2 be2:                                         *)
(*     1 - a1 a2 x + (a1^2 d2 + a2^2 d1 - 2 d1 d2) x^2 - a1 a2 d1 d2 x^3     *)
(*     + d1^2 d2^2 x^4                                                       *)
(*   HECKE_RECURRENCE_GEOMETRIC_SUM: the solution of u 0 = 1, u 1 = al + be, *)
(*     u(r + 1) = (al + be) u r - al be u(r - 1) is the sum over i <= r of   *)
(*     al^i be^(r - i)                                                       *)
(*   HECKE_RECURRENCE_NORM_BOUND: hence |u r| <= r + 1 if |al|, |be| <= 1    *)
(*   EULER_FACTOR_4_UNITARY_LOWER_BOUND: for |al| = |be| = 1 and 0 <= x < 1  *)
(*     the Euler factor of the pair (al,be) with its conjugate,              *)
(*     1 / ((1 - al cnj al x) (1 - al cnj be x) (1 - be cnj al x)            *)
(*          (1 - be cnj be x)),                                              *)
(*     is real and at least exp(|al + be|^2 x)                               *)
(*   CPRODUCT_ONE_SUB_ROOTS_UNITY: for n <> 0 the product of 1 - z y over    *)
(*     the z with z^n = 1 is 1 - y^n                                         *)
(* On the way:                                                               *)
(*   REAL_EXP_QUADRATIC_BOUND_LEMMA: (1 - x)^2 exp(2 x + x^2) <= 1 for       *)
(*     0 <= x <= 1 (a second order form of REAL_EXP_LE_INV_1_SUB)            *)
(*   EULER_FACTOR_REAL_LOWER_BOUND: exp((2 + 2 c) x) <=                      *)
(*     1 / ((1 - x)^2 (1 - 2 c x + x^2)) for c <= 1 and 0 <= x < 1           *)
(*   COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC, COMPLEX_POLYFUN_ROOTS_FACTOR: *)
(*     the roots of a polynomial function factor out, and the quotient has   *)
(*     the same leading coefficient                                          *)
(*   CPRODUCT_SUB_ROOTS_UNITY: the product of z - w over the w with w^n = 1  *)
(*     is z^n - 1                                                            *)
(*                                                                           *)
(* Method. The lower bound: the factor is 1 / ((1 - x)^2 d) with d = 1 - 2 c *)
(* x + x^2 and c = Re(al cnj be), |al + be|^2 = 2 + 2 c, and exp((2 + 2 c)   *)
(* x) = exp(2 x + x^2) exp(-(d - 1)), where exp(2 x + x^2) <= 1 / (1 - x)^2  *)
(* (the derivative of (1 - t)^2 exp(2 t + t^2) is -2 t^2 (1 - t) exp(..) <=  *)
(* 0) and d <= exp(d - 1). (Factor by factor the bound is false: 1 / d is    *)
(* less than exp(2 c x) for c = 0.) The roots of unity: z^n - 1 has the n    *)
(* roots w with w^n = 1, so it is the product of the z - w times a           *)
(* polynomial of degree 0 with the leading coefficient 1.                    *)
(* ========================================================================= *)

needs "Multivariate/zeta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Euler factor of degree four as a polynomial.                          *)
(* ------------------------------------------------------------------------- *)

let EULER_FACTOR_4_POLYNOMIAL = prove
 (`!al1 be1 al2 be2 x.
        (Cx(&1) - al1 * al2 * x) * (Cx(&1) - al1 * be2 * x) *
        (Cx(&1) - be1 * al2 * x) * (Cx(&1) - be1 * be2 * x) =
        Cx(&1) - (al1 + be1) * (al2 + be2) * x +
        ((al1 + be1) pow 2 * (al2 * be2) + (al2 + be2) pow 2 * (al1 * be1) -
         Cx(&2) * (al1 * be1) * (al2 * be2)) * x pow 2 -
        (al1 + be1) * (al2 + be2) * (al1 * be1) * (al2 * be2) * x pow 3 +
        (al1 * be1) pow 2 * (al2 * be2) pow 2 * x pow 4`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Hecke recurrence: its solution is a geometric sum.                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_RECURRENCE_GEOMETRIC_SUM = prove
 (`!(u:num->complex) al be r.
        u 0 = Cx(&1) /\ u 1 = al + be /\
        (!r. 1 <= r ==> u(r + 1) = (al + be) * u r - (al * be) * u(r - 1))
        ==> u r = vsum (0..r) (\i. al pow i * be pow (r - i))`,
  let lemma = prove
   (`!(al:complex) (be:complex) r.
        vsum (0..SUC r) (\i. al pow i * be pow (SUC r - i)) =
        be * vsum (0..r) (\i. al pow i * be pow (r - i)) + al pow (SUC r)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; complex_pow;
                COMPLEX_MUL_RID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= r ==> SUC r - i = SUC(r - i)`;
                 complex_pow] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (u:num->complex) n =
        vsum (0..n) (\i. al pow i * be pow (n - i)) /\
        u (SUC n) = vsum (0..SUC n) (\i. al pow i * be pow (SUC n - i))`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[lemma; VSUM_SING_NUMSEG; SUB_REFL; complex_pow;
                COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN CONV_TAC COMPLEX_RING;
    POP_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ARITH_RULE `1 <= SUC n`;
                ARITH_RULE `SUC n + 1 = SUC(SUC n)`; SUC_SUB1] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[lemma; complex_pow] THEN CONV_TAC COMPLEX_RING]);;

let HECKE_RECURRENCE_NORM_BOUND = prove
 (`!(u:num->complex) al be r.
        u 0 = Cx(&1) /\ u 1 = al + be /\
        (!r. 1 <= r ==> u(r + 1) = (al + be) * u r - (al * be) * u(r - 1)) /\
        norm al <= &1 /\ norm be <= &1
        ==> norm(u r) <= &r + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:num->complex`; `al:complex`; `be:complex`; `r:num`]
    HECKE_RECURRENCE_GEOMETRIC_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum (0..r) (\i. &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_POW_1_LE];
    REWRITE_TAC[SUM_CONST_NUMSEG; SUB_0; REAL_MUL_RID; GSYM REAL_OF_NUM_ADD;
                REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A second order bound for the exponential, and the lower bound for the     *)
(* Euler factor of a unitary pair with its conjugate.                        *)
(* ------------------------------------------------------------------------- *)

let REAL_EXP_QUADRATIC_BOUND_LEMMA = prove
 (`!x. &0 <= x /\ x <= &1
       ==> (&1 - x) pow 2 * exp(&2 * x + x pow 2) <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real. (&1 - t) pow 2 * exp(&2 * t + t pow 2)`;
    `\t:real. --(&2) * t pow 2 * (&1 - t) * exp(&2 * t + t pow 2)`;
    `&0:real`; `x:real`] REAL_MVT_VERY_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_EXP_0; REAL_MUL_LID; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= p * q ==> u - &1 = (--(&2) * p) * q ==> u <= &1`) THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC);;

let EULER_FACTOR_REAL_LOWER_BOUND = prove
 (`!c x. c <= &1 /\ &0 <= x /\ x < &1
         ==> exp((&2 + &2 * c) * x) <=
             inv((&1 - x) pow 2 * (&1 - &2 * c * x + x pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 + &2 * c) * x =
    (&2 * x + x pow 2) + --((&1 - &2 * c * x + x pow 2) - &1)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_EXP_ADD] THEN
  REWRITE_TAC[REAL_EXP_NEG; REAL_INV_MUL] THEN
  SUBGOAL_THEN `&0 < (&1 - x) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `inv(y:real) = &1 / y`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `a * b <= &1 ==> b * a <= &1`) THEN
    MATCH_MP_TAC REAL_EXP_QUADRATIC_BOUND_LEMMA THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(&1 - x) pow 2` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= x * (&1 - c)
        ==> (&1 - x) pow 2 <= &1 - &2 * c * x + x pow 2`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `(&1 - &2 * c * x + x pow 2) - &1` REAL_EXP_LE_X) THEN
      REAL_ARITH_TAC]]);;

let EULER_FACTOR_4_UNITARY_LOWER_BOUND = prove
 (`!al be x.
        norm al = &1 /\ norm be = &1 /\ &0 <= x /\ x < &1
        ==> real(inv((Cx(&1) - al * cnj al * Cx x) *
                     (Cx(&1) - al * cnj be * Cx x) *
                     (Cx(&1) - be * cnj al * Cx x) *
                     (Cx(&1) - be * cnj be * Cx x))) /\
            exp(norm(al + be) pow 2 * x) <=
            Re(inv((Cx(&1) - al * cnj al * Cx x) *
                   (Cx(&1) - al * cnj be * Cx x) *
                   (Cx(&1) - be * cnj al * Cx x) *
                   (Cx(&1) - be * cnj be * Cx x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c = Re(al * cnj be)` THEN
  SUBGOAL_THEN `al * cnj al = Cx(&1) /\ be * cnj be = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; COMPLEX_POW_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&1) - al * cnj be * Cx x) * (Cx(&1) - be * cnj al * Cx x) =
    Cx(&1 - &2 * c * x + x pow 2)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `al * cnj be` (CONJUNCT1 COMPLEX_ADD_CNJ)) THEN
    MP_TAC(SPEC `al * cnj be` COMPLEX_MUL_CNJ) THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_CNJ; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ;
                    REAL_MUL_LID; COMPLEX_POW_ONE] THEN
    REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(al + be) pow 2 = &2 + &2 * c` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD] THEN
    MP_TAC(INST [`al:complex`,`z:complex`] COMPLEX_SQNORM) THEN
    MP_TAC(INST [`be:complex`,`z:complex`] COMPLEX_SQNORM) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[complex_mul; cnj; RE; IM] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `c <= &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `al * cnj be` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&1) - al * cnj al * Cx x) * (Cx(&1) - al * cnj be * Cx x) *
    (Cx(&1) - be * cnj al * Cx x) * (Cx(&1) - be * cnj be * Cx x) =
    Cx((&1 - x) pow 2 * (&1 - &2 * c * x + x pow 2))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(Cx(&1) - (al * cnj al) * Cx x) * (Cx(&1) - (be * cnj be) * Cx x) *
      ((Cx(&1) - al * cnj be * Cx x) * (Cx(&1) - be * cnj al * Cx x))` THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_INV; REAL_CX; RE_CX] THEN
  MATCH_MP_TAC EULER_FACTOR_REAL_LOWER_BOUND THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The roots of a polynomial function factor out, with the same leading      *)
(* coefficient.                                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC = prove
 (`!a c n. 1 <= n /\ vsum(0..n) (\i. c i * a pow i) = Cx(&0)
           ==> ?b. b(n - 1) = c n /\
                   !z. vsum(0..n) (\i. c i * z pow i) =
                       (z - a) * vsum(0..n-1) (\i. b i * z pow i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\j. vsum (j + 1..n) (\i. (c:num->complex) i * a pow (i - j - 1))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUB_ADD; VSUM_SING_NUMSEG] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> n - (n - 1) - 1 = 0`; complex_pow;
                 COMPLEX_MUL_RID];
    X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL [`c:num->complex`; `z:complex`; `a:complex`; `n:num`]
      COMPLEX_SUB_POLYFUN) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO]]);;

let COMPLEX_POLYFUN_ROOTS_FACTOR = prove
 (`!s. FINITE s
       ==> !n c. CARD s <= n /\
                 (!a. a IN s ==> vsum(0..n) (\i. c i * a pow i) = Cx(&0))
                 ==> ?b. b(n - CARD s) = c n /\
                         !z. vsum(0..n) (\i. c i * z pow i) =
                             cproduct s (\a. z - a) *
                             vsum(0..n - CARD s) (\i. b i * z pow i)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `c:num->complex` THEN
    REWRITE_TAC[CARD_CLAUSES; SUB_0; CPRODUCT_CLAUSES; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `s:complex->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->complex`] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "roots"))) THEN
  MP_TAC(ISPECL [`a:complex`; `c:num->complex`; `n:num`]
    COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - 1`; `b1:num->complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w:complex = a` THENL
     [UNDISCH_TAC `(w:complex) IN s` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "roots" (MP_TAC o SPEC `w:complex`) THEN
    USE_THEN "fac" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->complex` THEN
  ASM_REWRITE_TAC[ARITH_RULE `n - SUC m = (n - 1) - m`;
                  GSYM COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The roots of unity: z^n - 1 is the product of the z - w, and 1 - y^n is   *)
(* the product of the 1 - w y.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_SUB_CONST_POLYFUN = prove
 (`!n a z.
        1 <= n
        ==> vsum(0..n) (\i. (if i = 0 then --a else if i = n then Cx(&1)
                             else Cx(&0)) * z pow i) =
            z pow n - a`,
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_1; LE_0] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[LE_1; ARITH_RULE `1 <= n /\ 1 <= i /\ i <= n - 1
                           ==> ~(i = n)`] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; complex_pow; COMPLEX_MUL_RID] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING);;

let CPRODUCT_SUB_ROOTS_UNITY = prove
 (`!n z. ~(n = 0)
         ==> cproduct {w | w pow n = Cx(&1)} (\w. z - w) =
             z pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `{w:complex | w pow n = Cx(&1)}`
    COMPLEX_POLYFUN_ROOTS_FACTOR) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`;
    `\i. if i = 0 then --Cx(&1) else if i = n then Cx(&1) else Cx(&0)`]) THEN
  ASM_SIMP_TAC[COMPLEX_POW_SUB_CONST_POLYFUN; LE_REFL; SUB_REFL;
               IN_ELIM_THM; COMPLEX_SUB_REFL; VSUM_SING_NUMSEG; complex_pow;
               COMPLEX_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:complex`))) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let CPRODUCT_ONE_SUB_ROOTS_UNITY = prove
 (`!n y. ~(n = 0)
         ==> cproduct {z | z pow n = Cx(&1)} (\z. Cx(&1) - z * y) =
             Cx(&1) - y pow n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `y = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; CPRODUCT_1;
                    COMPLEX_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {z | z pow n = Cx(&1)} /\ CARD {z | z pow n = Cx(&1)} = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY; LE_1];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {z | z pow n = Cx(&1)} (\z. y * (inv y - z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `~(y = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_MUL; CPRODUCT_CONST; CPRODUCT_SUB_ROOTS_UNITY] THEN
  REWRITE_TAC[COMPLEX_POW_INV] THEN
  SUBGOAL_THEN `~(y pow n = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`y pow n`,`w:complex`) THEN CONV_TAC COMPLEX_FIELD);;
