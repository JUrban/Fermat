(* ========================================================================= *)
(* Euler's formula for zeta(2m) and the rational q-expansion of the          *)
(* Eisenstein series. With                                                   *)
(* B_n = bernoulli n (&0) (Multivariate/realanalysis.ml):                    *)
(*   zeta(2m) = (-1)^(m+1) 2^(2m-1) pi^(2m) B_2m / (2m)!   (m >= 1),         *)
(*   eisconst k = -2k / B_k   (k >= 4 even),                                 *)
(* so the normalized Eisenstein series eisenstein_e k = 1 - (2k / B_k) sum   *)
(* sigma_(k-1)(n) q^n has rational q-coefficients.                           *)
(*                                                                           *)
(*   ZETA_EVEN_ROW_SUMS, ZETA_EVEN_COL_SUMS, ZETA_EVEN_DOUBLE_USUMMABLE and  *)
(*   COT_PI_ZETA_SERIES (pi cot(pi w) - 1/w by zeta values),                 *)
(*   COT_PI_BERNOULLI_SERIES (by Bernoulli numbers) and                      *)
(*   ODD_POWER_SERIES_UNIQUE.                                                *)
(*                                                                           *)
(*   ZETAK_EVEN_BERNOULLI (Euler's formula).                                 *)
(*                                                                           *)
(*   REAL_NEG4_POW_SPLIT, EISCONST_BERNOULLI, EISNCOEFF_BERNOULLI and        *)
(*   QCOEFF_EISNORM_BERNOULLI.                                               *)
(*                                                                           *)
(*   EISNORM_QCOEFF_P_INTEGRAL_DVD (for a prime p with (p - 1) dividing k    *)
(*   and m >= 1, s * a_m(eisenstein_e k) is an integer divisible by p for    *)
(*   some s prime to p; by BERNOULLI_VSC_PRIME_CONG of                       *)
(*   modcurve_starbank.ml).                                                  *)
(*                                                                           *)
(* Proofs. For 0 < |w| < 1 the partial fractions of the cotangent            *)
(* (ZSUMS_COT) give pi cot(pi w) - 1/w = sum_(n>=1) 2w / (w^2 - n^2);        *)
(* expanding each term in powers of w / n and summing the absolutely         *)
(* summable double family by columns (FAMILY_SUMS_FST, FAMILY_SUMS_SND)      *)
(* gives the series with coefficients -2 zeta(2m). CCOT_CONVERGES gives the  *)
(* same function with the coefficients (-4)^m pi^(2m) B_2m / (2m)!. Divided  *)
(* by w, both become power series in u = w^2 that agree on the punctured     *)
(* disc, so their coefficients agree (POWER_SERIES_UNIQUE). Then eisconst k  *)
(* = (-2 pi i)^k / ((k-1)! zeta(k)) simplifies.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

needs "FLT/mf_structure.ml";;
needs "FLT/modcurve_starbank.ml";;
let mf_zetaeven_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The cotangent by zeta values. For 0 < |w| < 1, ZSUMS_COT folded gives     *)
(* pi cot(pi w) - 1/w = sum_(n>=1) 2w / (w^2 - n^2), each term is sum_(m>=1) *)
(* -2 w^(2m-1) / n^(2m), and the double family is absolutely summable, so    *)
(* the sum by columns is sum_(m>=1) -2 zeta(2m) w^(2m-1).                    *)
(* ------------------------------------------------------------------------- *)

let ZETA_EVEN_ROW_SUMS = prove
 (`!w n. norm w < &1 /\ 1 <= n
         ==> ((\m. --Cx(&2) * w pow (2 * m - 1) / Cx(&n) pow (2 * m)) sums
              (Cx(&2) * w / (w pow 2 - Cx(&n) pow 2))) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &n pow 2 /\ norm(w:complex) pow 2 < &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[NORM_POS_LE; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&n) = Cx(&0)) /\ ~(w pow 2 = Cx(&n) pow 2) /\
    norm(w pow 2 / Cx(&n) pow 2) < &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                  REAL_ABS_NUM] THEN
      SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_LDIV_EQ]] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `\m. --Cx(&2) * w pow (2 * m - 1) / Cx(&n) pow (2 * m)`;
                 `Cx(&2) * w / (w pow 2 - Cx(&n) pow 2)`; `0`]
                   SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `Cx(&2) * w / (w pow 2 - Cx(&n) pow 2) =
    (--Cx(&2) * w / Cx(&n) pow 2) *
    (w pow 2 / Cx(&n) pow 2) pow 0 / (Cx(&1) - w pow 2 / Cx(&n) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_pow] THEN
    UNDISCH_TAC `~(w pow 2 = Cx(&n) pow 2)` THEN
    UNDISCH_TAC `~(Cx(&n) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\x. (--Cx(&2) * w / Cx(&n) pow 2) *
                  (w pow 2 / Cx(&n) pow 2) pow x` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `2 * (x + 1) - 1 = 2 * x + 1`;
                ARITH_RULE `2 * (x + 1) = 2 * x + 2`] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_DIV; COMPLEX_POW_POW;
                COMPLEX_POW_1] THEN
    SUBGOAL_THEN `~(Cx(&n) pow (2 * x) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(&n) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MATCH_MP_TAC SUMS_GP THEN ASM_REWRITE_TAC[]]);;

let ZETA_EVEN_COL_SUMS = prove
 (`!w m. 1 <= m
         ==> ((\n. --Cx(&2) * w pow (2 * m - 1) / Cx(&n) pow (2 * m)) sums
              ((--Cx(&2) * w pow (2 * m - 1)) * Cx(zetak(2 * m)))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `2 * m` ZETAK_SUMS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_SUMS_OFFSET)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; SUM_SING; REAL_POW_ZERO] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> ~(2 * m = 0)`; REAL_INV_0;
               REAL_SUB_RZERO] THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `--Cx(&2) * w pow (2 * m - 1)` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[CX_INV; CX_POW; complex_div; COMPLEX_MUL_ASSOC]);;

let ZETA_EVEN_DOUBLE_USUMMABLE = prove
 (`!w. norm w < &1
       ==> family_summable (from 1 CROSS from 1)
             (\x. --Cx(&2) * w pow (2 * SND x - 1) /
                  Cx(&(FST x)) pow (2 * SND x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
  MAP_EVERY EXISTS_TAC
   [`\n. &2 / (&1 - norm(w:complex)) * inv(&n pow 2)`;
    `&2 / (&1 - norm(w:complex)) * zetak 2`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &2 / (&1 - norm(w:complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `u:num->bool`] THEN
    REWRITE_TAC[IN_FROM] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum u (\j. &2 * inv(&n pow 2) * norm(w:complex) pow (j - 1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `1 <= j` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET; IN_FROM]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; NORM_NEG;
                  COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO_INV THEN
        ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
          ASM_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
          ASM_ARITH_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    REWRITE_TAC[REAL_ARITH
     `&2 * i * s <= &2 / r * i <=> i * (&2 * s) <= i * (&2 / r)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN
     `((\j. norm(w:complex) pow (j - 1)) real_sums
       inv(&1 - norm(w:complex))) (from 1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`1`; `\j. norm(w:complex) pow (j - 1)`;
                     `inv(&1 - norm(w:complex))`; `0`] REAL_SUMS_REINDEX) THEN
      REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`0`; `norm(w:complex)`] REAL_SUMS_GP) THEN
      ASM_SIMP_TAC[REAL_ABS_NORM; real_pow; real_div; REAL_MUL_LID];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
      ASM_MESON_TAC[REAL_SUMS_SUMMABLE]];
    X_GEN_TAC `J:num->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[zetak] THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC]);;

let COT_PI_ZETA_SERIES = prove
 (`!w. ~(w = Cx(&0)) /\ norm w < &1
       ==> ((\m. (--Cx(&2) * w pow (2 * m - 1)) * Cx(zetak(2 * m))) sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w)) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(csin(Cx pi * w) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CSIN_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `w = Cx x` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `Cx pi * w = Cx(x * pi)` THEN
      REWRITE_TAC[CX_MUL] THEN MP_TAC PI_NZ THEN
      REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_CX; CX_INJ]) THEN
    ASM_MESON_TAC[REAL_ABS_INTEGER_LEMMA; REAL_NOT_LE];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \x. --Cx(&2) * w pow (2 * SND x - 1) /
            Cx(&(FST x)) pow (2 * SND x)` THEN
  SUBGOAL_THEN `family_summable (from 1 CROSS from 1) (a:num#num->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC ZETA_EVEN_DOUBLE_USUMMABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN from 1
        ==> family_sum (from 1) (\j. (a:num#num->complex)(n,j)) =
            Cx(&2) * w / (w pow 2 - Cx(&n) pow 2)`
  (LABEL_TAC "row") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\j. (a:num#num->complex)(n,j)`; `from 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUM_SERIES THEN MATCH_MP_TAC FAMILY_SUMMABLE_ROW THEN
      EXISTS_TAC `from 1` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "a" THEN REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC ZETA_EVEN_ROW_SUMS THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_FROM]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN from 1
        ==> family_sum (from 1) (\i. (a:num#num->complex)(i,m)) =
            (--Cx(&2) * w pow (2 * m - 1)) * Cx(zetak(2 * m))`
  (LABEL_TAC "col") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\i. (a:num#num->complex)(i,m)`; `from 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUM_SERIES THEN MATCH_MP_TAC USUMMABLE_COL THEN
      EXISTS_TAC `from 1` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "a" THEN REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC ZETA_EVEN_COL_SUMS THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_FROM]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_sum (from 1 CROSS from 1) (a:num#num->complex) =
    Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. family_sum (from 1) (\j. (a:num#num->complex)(n,j))`; `from 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMS_SERIES THEN MATCH_MP_TAC FAMILY_SUMS_FST THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `zfold (\n. inv(w + Cx(real_of_int n)))` THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "row" (fun th -> ASM_SIMP_TAC[th]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_FROM]) THEN
      SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[zfold; INT_OF_NUM_EQ; int_neg_th; int_of_num_th;
                      CX_NEG] THEN
      SUBGOAL_THEN
       `~(w + Cx(&n) = Cx(&0)) /\ ~(w + --Cx(&n) = Cx(&0))`
      MP_TAC THENL
       [SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
        CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real` o
          MATCH_MP (COMPLEX_RING `w + x = Cx(&0) ==> w = --x`)) THEN
        REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:complex` ZSUMS_COT) THEN ASM_REWRITE_TAC[zsums] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`] o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      SUMS_OFFSET)) THEN
    REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; zfold] THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\m. family_sum (from 1) (\i. (a:num#num->complex)(i,m))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN USE_THEN "col" (fun th ->
      ASM_SIMP_TAC[th]);
    MATCH_MP_TAC FAMILY_SUMS_SERIES THEN MATCH_MP_TAC FAMILY_SUMS_SND THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent by Bernoulli numbers (CCOT_CONVERGES at pi w), and the      *)
(* uniqueness of the coefficients of series in odd powers of w, through      *)
(* power series in u = w^2 (POWER_SERIES_UNIQUE).                            *)
(* ------------------------------------------------------------------------- *)

let COT_PI_BERNOULLI_SERIES = prove
 (`!w. norm w < &1
       ==> ((\m. Cx((-- &4) pow m * pi pow (2 * m) * bernoulli (2 * m) (&0) /
                    &(FACT(2 * m))) * w pow (2 * m - 1)) sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w)) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w =
    Cx pi * (Cx(&1) / ctan(Cx pi * w) - inv(Cx pi * w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ctan] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID; COMPLEX_INV_MUL;
                COMPLEX_INV_INV] THEN
    MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. Cx pi * ((--Cx(&4) pow n / Cx(&(FACT(2 * n))) *
                  Cx(bernoulli (2 * n) (&0))) *
                 (Cx pi * w) pow (2 * n - 1))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `pi pow (2 * n) = pi * pi pow (2 * n - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_DIV; CX_POW; CX_NEG; COMPLEX_POW_MUL] THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC CCOT_CONVERGES THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MP_TAC PI_POS THEN
    SIMP_TAC[REAL_ARITH `&0 < pi ==> abs pi = pi`] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]]);;

let ODD_POWER_SERIES_UNIQUE = prove
 (`!a b f.
        (!w. ~(w = Cx(&0)) /\ norm w < &1
             ==> ((\m. a m * w pow (2 * m - 1)) sums f w) (from 1) /\
                 ((\m. b m * w pow (2 * m - 1)) sums f w) (from 1))
        ==> !m. 1 <= m ==> a m = b m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:num->complex.
        (!w. ~(w = Cx(&0)) /\ norm w < &1
             ==> ((\m. c m * w pow (2 * m - 1)) sums f w) (from 1))
        ==> (!u. ~(u = Cx(&0)) /\ norm u < &1
                 ==> ((\j. c(j + 1) * u pow j) sums
                      (f(csqrt u) / csqrt u)) (from 0)) /\
            (!u. u IN ball(Cx(&0),&1)
                 ==> ((\j. c(j + 1) * (u - Cx(&0)) pow j) sums
                      infsum (from 0) (\j. c(j + 1) * u pow j)) (from 0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `csqrt u pow 2 = u /\ ~(csqrt u = Cx(&0)) /\ norm(csqrt u) < &1`
      MP_TAC THENL
       [ASM_REWRITE_TAC[CSQRT; CSQRT_EQ_0] THEN
        MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_NORM_POW; CSQRT; REAL_POS;
                        REAL_POW_ONE];
        ALL_TAC] THEN
      SPEC_TAC(`csqrt u`,`v:complex`) THEN GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`1`; `\m. (c:num->complex) m * v pow (2 * m - 1)`;
                     `(f:complex->complex) v`; `0`] SUMS_REINDEX) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      DISCH_THEN(MP_TAC o SPEC `inv v:complex` o
        MATCH_MP SERIES_COMPLEX_LMUL) THEN
      SUBGOAL_THEN `(f:complex->complex) v / v = inv v * f v` SUBST1_TAC THENL
       [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `2 * (j + 1) - 1 = 2 * j + 1`] THEN
      UNDISCH_TAC `v pow 2 = u:complex` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_POW; COMPLEX_POW_1] THEN
      UNDISCH_TAC `~(v = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      DISCH_TAC THEN X_GEN_TAC `u:complex` THEN
      REWRITE_TAC[COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO] THEN DISCH_TAC THEN
      REWRITE_TAC[SUMS_INFSUM] THEN MATCH_MP_TAC SERIES_ABSCONV_IMP_CONV THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV THEN
      EXISTS_TAC `Cx((&1 + norm(u:complex)) / &2)` THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUMS_SUMMABLE THEN
        EXISTS_TAC `f(csqrt(Cx((&1 + norm(u:complex)) / &2))) /
                    csqrt(Cx((&1 + norm(u:complex)) / &2))` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[CX_INJ; COMPLEX_NORM_CX] THEN
        MP_TAC(ISPEC `u:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
        MP_TAC(ISPEC `u:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:num->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num->complex`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`\u. infsum (from 0) (\j. (a:num->complex)(j + 1) * u pow j)`;
    `\u. infsum (from 0) (\j. (b:num->complex)(j + 1) * u pow j)`;
    `\j. (a:num->complex)(j + 1)`; `\j. (b:num->complex)(j + 1)`;
    `from 0`; `&1`; `&1`; `ball(Cx(&0),&1) DELETE Cx(&0)`; `Cx(&0)`]
   POWER_SERIES_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_DELETE; COMPLEX_IN_BALL_0] THEN
      X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(f:complex->complex)(csqrt u) / csqrt u` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[LIMPT_DELETE; LIMPT_BALL; CENTRE_IN_CBALL] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[IN_FROM; LE_0] THEN DISCH_TAC THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
    ASM_SIMP_TAC[SUB_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Euler's formula: zeta(2m) = (-1)^(m+1) 2^(2m-1) pi^(2m) B_2m / (2m)!,     *)
(* with B_n = bernoulli n (&0).                                              *)
(* ------------------------------------------------------------------------- *)

let ZETAK_EVEN_BERNOULLI = prove
 (`!m. 1 <= m
       ==> zetak(2 * m) =
           (-- &1) pow (m + 1) * &2 pow (2 * m - 1) * pi pow (2 * m) *
           bernoulli (2 * m) (&0) / &(FACT(2 * m))`,
  MP_TAC(ISPECL
   [`\m. --Cx(&2) * Cx(zetak(2 * m))`;
    `\m. Cx((-- &4) pow m * pi pow (2 * m) * bernoulli (2 * m) (&0) /
            &(FACT(2 * m)))`;
    `\w. Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w`]
   ODD_POWER_SERIES_UNIQUE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `w:complex` COT_PI_ZETA_SERIES) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC COT_PI_BERNOULLI_SERIES THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; CX_INJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(-- &4) pow m = (-- &1) pow m * &2 * &2 pow (2 * m - 1)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> SUC(2 * m - 1) = 2 * m`] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The constant of the normalized Eisenstein series: eisconst k is -2k / B_k *)
(* for k >= 4 even, so eisenstein_e k = 1 - (2k / B_k) sum sigma_(k-1)(n)    *)
(* q^n has rational q-coefficients.                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_NEG4_POW_SPLIT = prove
 (`!m. 1 <= m ==> (-- &4) pow m = (-- &1) pow m * &2 * &2 pow (2 * m - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> SUC(2 * m - 1) = 2 * m`] THEN
  REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let EISCONST_BERNOULLI = prove
 (`!k. 4 <= k /\ EVEN k
       ==> eisconst k = Cx(--(&2 * &k) / bernoulli k (&0))`,
  GEN_TAC THEN REWRITE_TAC[EVEN_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[eisconst] THEN ASM_SIMP_TAC[ZETAK_EVEN_BERNOULLI] THEN
  SUBGOAL_THEN
   `(--(Cx(&2) * Cx pi * ii)) pow (2 * m) =
    Cx((-- &1) pow m * &2 * &2 pow (2 * m - 1) * pi pow (2 * m))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `(--(Cx(&2) * Cx pi * ii)) pow 2 = Cx(-- &4 * pi pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_NEG; CX_POW] THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_POW; CX_INJ; REAL_POW_MUL; REAL_POW_POW] THEN
    ASM_SIMP_TAC[REAL_NEG4_POW_SPLIT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(FACT(2 * m)) = &(2 * m) * &(FACT(2 * m - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    MP_TAC(SPEC `2 * m - 1` (CONJUNCT2 FACT)) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> SUC(2 * m - 1) = 2 * m`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
  SUBGOAL_THEN
   `~(bernoulli (2 * m) (&0) = &0) /\ ~(pi pow (2 * m) = &0) /\
    ~(&2 pow (2 * m - 1) = &0) /\ ~((-- &1) pow m = &0) /\
    ~(&(FACT(2 * m - 1)) = &0) /\ ~(&(2 * m) = &0)`
  MP_TAC THENL
   [REWRITE_TAC[BERNOULLI_NUMBER_EQ_0; REAL_POW_EQ_0; PI_NZ; REAL_OF_NUM_EQ;
                FACT_NZ; ODD_MULT; ARITH] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN CONV_TAC REAL_FIELD);;

let EISNCOEFF_BERNOULLI = prove
 (`!k n. 4 <= k /\ EVEN k
         ==> eisncoeff k n =
             if n = 0 then Cx(&1)
             else
                 Cx(--(&2 * &k) / bernoulli k (&0) *
                    &(divisor_sum (k - 1) n))`,
  SIMP_TAC[eisncoeff; EISCONST_BERNOULLI; CX_MUL]);;

let QCOEFF_EISNORM_BERNOULLI = prove
 (`!k n. 4 <= k /\ EVEN k
         ==> qcoefficient (&1) (eisenstein_e k) n =
             if n = 0 then Cx(&1)
             else
                 Cx(--(&2 * &k) / bernoulli k (&0) *
                    &(divisor_sum (k - 1) n))`,
  SIMP_TAC[QCOEFF_EISNORM; EISNCOEFF_BERNOULLI]);;
the_interface := mf_zetaeven_saved_interface;;
