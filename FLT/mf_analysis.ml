(* ========================================================================= *)
(* Analytic infrastructure for level one: the cotangent partial fractions,   *)
(* sums over Z, the Lipschitz formula, zeta(2), and unordered sums of        *)
(* absolutely summable families.                                             *)
(*                                                                           *)
(* The expansion pi cot(pi w) = sum_{n in Z} 1/(w+n) is derived from the     *)
(* sine product (CSIN_PRODUCT) by locally uniform convergence of its partial *)
(* products and their logarithmic derivatives. Sums over Z are symmetric     *)
(* partial sums folded onto series over num (zsums). Termwise                *)
(* differentiation gives the Lipschitz formula                               *)
(*   sum_{n in Z} (w+n)^-k = (-2 pi i)^k/(k-1)! sum_{m>=1} m^(k-1) q^m       *)
(* on the upper half-plane, and at w = 1/2 the Basel sum zeta(2) = pi^2/6.   *)
(* The unordered sums of absolutely summable families over an arbitrary      *)
(* index set are the sums of families of Multivariate/family_sums.ml         *)
(* (family_sums, family_sum, family_summable); here are a few further rules  *)
(* for them and the bridges to series over num and to zsums.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 69 of the 71 theorems of this file are kept.  *)

needs "Multivariate/gamma.ml";;
(* Load 100/dirichlet.ml before mf_level1.ml defines the constants e2 and *)
(* delta: its Examples/mangoldt.ml uses e2 as a variable.                  *)
needs "100/dirichlet.ml";;
needs "FLT/mf_forms.ml";;
let mf_analysis_saved_interface = !the_interface;;
(* The sums of families over arbitrary index sets. The file is loaded behind *)
(* the line that saves the interface: it sets the priority of the complex    *)
(* numbers at its head, and the saved interface is put back at the end of    *)
(* this file.                                                                *)
needs "Multivariate/family_sums.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Locally uniform convergence of the sine product.                          *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_SUB_1_BOUND = prove
 (`!w:num->complex s.
        FINITE s
        ==> norm(cproduct s (\m. Cx(&1) + w m) - Cx(&1)) <=
            product s (\m. &1 + norm(w m)) - &1`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; PRODUCT_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_SUB_REFL;
              REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `s:num->bool`] THEN STRIP_TAC THEN
  ABBREV_TAC `p = cproduct s (\m. Cx(&1) + (w:num->complex) m)` THEN
  ABBREV_TAC `q = product s (\m. &1 + norm((w:num->complex) m))` THEN
  REWRITE_TAC[COMPLEX_RING
   `(Cx(&1) + w) * p - Cx(&1) = (Cx(&1) + w) * (p - Cx(&1)) + w`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + norm(w(a:num):complex)) * norm(p - Cx(&1)) +
              norm(w(a:num):complex)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= a ==> norm(x + y) <= a + norm y`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPECL [`Cx(&1)`; `w(a:num):complex`] NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    MATCH_MP_TAC(REAL_ARITH
     `(&1 + x) * u <= (&1 + x) * (q - &1)
      ==> (&1 + x) * u + x <= (&1 + x) * q - &1`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `w(a:num):complex` NORM_POS_LE) THEN REAL_ARITH_TAC]);;

let PRODUCT_1_PLUS_LE_EXP = prove
 (`!t:num->real s. FINITE s /\ (!m. m IN s ==> &0 <= t m)
         ==> product s (\m. &1 + t m) <= exp(sum s t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_EXP_SUM] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[REAL_EXP_LE_X] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let SINPROD_TERM_BOUND = prove
 (`!R z m. norm z <= R /\ 1 <= m
           ==> norm(--((z / Cx(pi * &m)) pow 2)) <=
               (R / pi) pow 2 * inv(&m pow 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_POW; COMPLEX_NORM_DIV;
              COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 < pi * &m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  REWRITE_TAC[GSYM REAL_POW_INV; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; PI_POS]);;

let SINPROD_PRODUCT_BOUND = prove
 (`!R z s. FINITE s /\ (!m. m IN s ==> 1 <= m) /\ norm z <= R
           ==> norm(cproduct s (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)) <=
               exp(sum s (\m. (R / pi) pow 2 * inv(&m pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product s (\m. &1 + (R / pi) pow 2 * inv(&m pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `Cx(&1) - w = Cx(&1) + --w`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(Cx(&1)) + norm(--((z / Cx(pi * &m)) pow 2))` THEN
    REWRITE_TAC[NORM_TRIANGLE; COMPLEX_NORM_CX; REAL_ABS_NUM;
      REAL_LE_LADD] THEN
    MATCH_MP_TAC SINPROD_TERM_BOUND THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC PRODUCT_1_PLUS_LE_EXP THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_INV_EQ;
             REAL_POS]]);;

let SINPROD_SUB_1_BOUND = prove
 (`!R z s. FINITE s /\ (!m. m IN s ==> 1 <= m) /\ norm z <= R
           ==> norm(cproduct s (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
                    Cx(&1)) <=
               exp(sum s (\m. (R / pi) pow 2 * inv(&m pow 2))) - &1`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `Cx(&1) - w = Cx(&1) + --w`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_SUB_1_BOUND o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y - &1 ==> x <= z - &1`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product s (\m. &1 + (R / pi) pow 2 * inv(&m pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `--((z / Cx(pi * &m)) pow 2)` NORM_POS_LE) THEN
    MP_TAC(SPECL [`R:real`; `z:complex`; `m:num`] SINPROD_TERM_BOUND) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC PRODUCT_1_PLUS_LE_EXP THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_INV_EQ;
             REAL_POS]]);;

let CPRODUCT_ADD_SPLIT = prove
 (`!f:num->complex m n p.
        m <= n + 1
        ==> cproduct(m..n+p) f = cproduct(m..n) f * cproduct(n+1..n+p) f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NUMSEG_ADD_SPLIT] THEN
  MATCH_MP_TAC CPRODUCT_UNION THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  REWRITE_TAC[DISJOINT_NUMSEG] THEN ARITH_TAC);;

let sinp = new_definition
 `sinp n z = z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)`;;

let SINP_LIMIT = prove
 (`!z. ((\n. sinp n z) --> csin z) sequentially`,
  REWRITE_TAC[sinp; CSIN_PRODUCT]);;

let SINP_UNIFORM = prove
 (`!R e. &0 < e
         ==> ?N. !n z. N <= n /\ norm z <= R ==> norm(sinp n z - csin z) <= e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b = \m. (R / pi) pow 2 * inv(&m pow 2)` THEN
  SUBGOAL_THEN `!m. &0 <= (b:num->real) m` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_INV_EQ;
             REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_summable (from 1) b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = real_infsum (from 1) b` THEN
  SUBGOAL_THEN `!n. sum(1..n) b <= B` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "B" THEN
    SUBGOAL_THEN `1..n = from 1 INTER (0..n)` SUBST1_TAC THENL
     [REWRITE_TAC[FROM_INTER_NUMSEG]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kk = max (&1) (abs R) * exp B` THEN
  SUBGOAL_THEN `&0 < kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `min (inv(&2)) (e / (&2 * kk))` o
    REWRITE_RULE[REAL_SUMMABLE_CAUCHY]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[NORM_SUB] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC `\p. sinp p z - sinp n z` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[SINP_LIMIT; LIM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  REWRITE_TAC[sinp] THEN
  REWRITE_TAC[MATCH_MP CPRODUCT_ADD_SPLIT (ARITH_RULE `1 <= n + 1`)] THEN
  REWRITE_TAC[COMPLEX_RING `z * p * q - z * p = z * p * (q - Cx(&1))`] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ABBREV_TAC `tt = sum(n+1..n+q) b` THEN
  SUBGOAL_THEN `&0 <= tt /\ tt < min (inv(&2)) (e / (&2 * kk))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`n + 1`; `n + q:num`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[FROM_INTER_NUMSEG_GEN] THEN
      REWRITE_TAC[ARITH_RULE `~(n + 1 < 1)`] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x < d ==> x < d`) THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `max (&1) (abs R) * exp B * (&2 * tt)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[NORM_POS_LE; REAL_LE_MUL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(sum(1..n) b)` THEN CONJ_TAC THENL
       [EXPAND_TAC "b" THEN MATCH_MP_TAC SINPROD_PRODUCT_BOUND THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC;
        ASM_REWRITE_TAC[REAL_EXP_MONO_LE]];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp tt - &1` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "tt" THEN EXPAND_TAC "b" THEN
        MATCH_MP_TAC SINPROD_SUB_1_BOUND THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC;
        MP_TAC(SPEC `tt:real` REAL_EXP_BOUND_LEMMA) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(kk * &2) * (e / (&2 * kk))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < kk` THEN CONV_TAC REAL_FIELD]]);;

let cotp = new_definition
 `cotp n z = inv z + vsum(1..n) (\m. Cx(&2) * z /
     (z pow 2 - Cx(pi * &m) pow 2))`;;

let CSIN_NZ_IMP = prove
 (`!z. ~(csin z = Cx(&0))
       ==> ~(z = Cx(&0)) /\
           !m. ~(z = Cx(pi * &m)) /\ ~(z = --Cx(pi * &m))`,
  GEN_TAC THEN REWRITE_TAC[CSIN_EQ_0; NOT_EXISTS_THM] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_LZERO];
    GEN_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&m`) THEN
      REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_SYM];
      FIRST_X_ASSUM(MP_TAC o SPEC `--(&m)`) THEN
      SIMP_TAC[INTEGER_CLOSED; GSYM CX_NEG; REAL_MUL_LNEG] THEN
      REWRITE_TAC[REAL_MUL_SYM]]]);;

let SINP_FACTOR_NZ = prove
 (`!z m. ~(csin z = Cx(&0)) /\ 1 <= m
         ==> ~(Cx(&1) - (z / Cx(pi * &m)) pow 2 = Cx(&0)) /\
             ~(z pow 2 - Cx(pi * &m) pow 2 = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CSIN_NZ_IMP) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT2) THEN
  SUBGOAL_THEN `~(Cx(pi * &m) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

let HAS_COMPLEX_DERIVATIVE_SINP = prove
 (`!n z. ~(csin z = Cx(&0))
         ==> (sinp n has_complex_derivative (sinp n z * cotp n z)) (at z)`,
  INDUCT_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CSIN_NZ_IMP) THENL
   [SUBGOAL_THEN `sinp 0 = \w. w` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; sinp; CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ] THEN
      REWRITE_TAC[COMPLEX_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[cotp; VSUM_CLAUSES_NUMSEG; ARITH_EQ; VECTOR_ADD_RID] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RINV; HAS_COMPLEX_DERIVATIVE_ID];
    ALL_TAC] THEN
  ABBREV_TAC `c = Cx(pi * &(SUC n))` THEN
  SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[CX_INJ; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ; NOT_SUC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `SUC n`] SINP_FACTOR_NZ) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sinp (SUC n) = \w. sinp n w * (Cx(&1) - (w / c) pow 2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[FUN_EQ_THM; sinp; CPRODUCT_CLAUSES_NUMSEG;
                ARITH_RULE `1 <= SUC n`; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sinp n`; `sinp n z * cotp n z`;
                 `\w. Cx(&1) - (w / c) pow 2`;
                 `--(Cx(&2) * z / c pow 2)`; `z:complex`]
         HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(c = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC(MESON[]
   `d = d' ==> (f has_complex_derivative d) net
               ==> (f has_complex_derivative d') net`) THEN
  REWRITE_TAC[cotp; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(z pow 2 - c pow 2 = Cx(&0))` THEN
  UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let OPEN_CSIN_NZ = prove
 (`open {w | ~(csin w = Cx(&0))}`,
  REWRITE_TAC[SET_RULE `{w:A | ~((f:A->complex) w = a)} =
              {w | f w IN (:complex) DELETE a}`] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[CONTINUOUS_AT_CSIN; OPEN_DELETE; OPEN_UNIV]);;

let SINP_NZ = prove
 (`!n z. ~(csin z = Cx(&0)) ==> ~(sinp n z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CSIN_NZ_IMP) THEN
  UNDISCH_TAC `sinp n z = Cx(&0)` THEN
  ASM_SIMP_TAC[sinp; COMPLEX_ENTIRE; CPRODUCT_EQ_0; FINITE_NUMSEG;
               IN_NUMSEG] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`z:complex`; `m:num`] SINP_FACTOR_NZ) THEN
  ASM_REWRITE_TAC[]);;

let COT_PARTIAL_FRACTIONS = prove
 (`!z. ~(csin z = Cx(&0))
       ==> ((\n. cotp n z) --> ccos z / csin z) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sinp`; `\n x. sinp n x * cotp n x`; `csin`;
                 `{w | ~(csin w = Cx(&0))}`]
         HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE) THEN
  REWRITE_TAC[OPEN_CSIN_NZ; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SINP]; ALL_TAC] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `{w | ~(csin w = Cx(&0))}` OPEN_CONTAINS_CBALL) THEN
    REWRITE_TAC[OPEN_CSIN_NZ; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`norm(x:complex) + d`; `e / &2`] SINP_UNIFORM) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `y:complex` THEN
    REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= e / &2 /\ &0 < e ==> x < e`) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(x:complex,y) <= d` THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':complex->complex`
             (MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g':complex->complex) z = ccos z` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`csin`; `z:complex`] THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CSIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sequentially`; `\n. sinp n z * cotp n z`; `\n. sinp n z`;
                 `ccos z`; `csin z`] LIM_COMPLEX_DIV) THEN
  ASM_REWRITE_TAC[SINP_LIMIT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`n:num`; `z:complex`] SINP_NZ) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_FIELD);;

let COT_SERIES = prove
 (`!z. ~(csin z = Cx(&0))
       ==> ((\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)) sums
            (ccos z / csin z - inv z)) (from 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COT_PARTIAL_FRACTIONS) THEN
  REWRITE_TAC[cotp] THEN
  DISCH_THEN(MP_TAC o C CONJ (ISPECL [`sequentially`; `inv z:complex`]
    LIM_CONST)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_SUB) THEN
  REWRITE_TAC[COMPLEX_RING `(i + v) - i:complex = v`]);;

(* ------------------------------------------------------------------------- *)
(* Sums over Z, as symmetric sums folded onto series over num.               *)
(* ------------------------------------------------------------------------- *)

let zfold = new_definition
 `zfold (f:int->complex) n = if n = 0 then f(&0) else f(&n) + f(--(&n))`;;

let zsums = new_definition
 `zsums (f:int->complex) l <=> (zfold f sums l) (from 0)`;;

let zsum = new_definition
 `zsum (f:int->complex) = @l. zsums f l`;;

let zsummable = new_definition
 `zsummable (f:int->complex) <=> ?l. zsums f l`;;

let ZSUMS_UNIQUE = prove
 (`!f l l'. zsums f l /\ zsums f l' ==> l = l'`,
  REWRITE_TAC[zsums] THEN MESON_TAC[SERIES_UNIQUE]);;

let ZSUM_UNIQUE = prove
 (`!f l. zsums f l ==> zsum f = l`,
  REWRITE_TAC[zsum] THEN MESON_TAC[ZSUMS_UNIQUE]);;

let ZSUMS_ZSUM = prove
 (`!f. zsummable f ==> zsums f (zsum f)`,
  REWRITE_TAC[zsummable] THEN MESON_TAC[ZSUM_UNIQUE]);;

let ZFOLD_ADD = prove
 (`!f g. zfold (\x. f x + g x) = \n. zfold f n + zfold g n`,
  REWRITE_TAC[FUN_EQ_THM; zfold] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let ZFOLD_SUB = prove
 (`!f g. zfold (\x. f x - g x) = \n. zfold f n - zfold g n`,
  REWRITE_TAC[FUN_EQ_THM; zfold] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let ZFOLD_CMUL = prove
 (`!c f. zfold (\x. c * f x) = \n. c * zfold f n`,
  REWRITE_TAC[FUN_EQ_THM; zfold] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let ZFOLD_NEG_ARG = prove
 (`!f. zfold (\x. f(--x)) = zfold f`,
  REWRITE_TAC[FUN_EQ_THM; zfold; INT_NEG_NEG; INT_NEG_0] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let ZSUMS_ADD = prove
 (`!f g l m. zsums f l /\ zsums g m ==> zsums (\x. f x + g x) (l + m)`,
  REWRITE_TAC[zsums; ZFOLD_ADD] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[ETA_AX]);;

let ZSUMS_SUB = prove
 (`!f g l m. zsums f l /\ zsums g m ==> zsums (\x. f x - g x) (l - m)`,
  REWRITE_TAC[zsums; ZFOLD_SUB] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SERIES_SUB THEN ASM_REWRITE_TAC[ETA_AX]);;

let ZSUMS_CMUL = prove
 (`!c f l. zsums f l ==> zsums (\x. c * f x) (c * l)`,
  REWRITE_TAC[zsums; ZFOLD_CMUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[ETA_AX]);;

let ZSUMS_NEG_ARG = prove
 (`!f l. zsums (\x. f(--x)) l <=> zsums f l`,
  REWRITE_TAC[zsums; ZFOLD_NEG_ARG]);;

let ZSUMS_EQ = prove
 (`!f g l. (!n. f n = g n) /\ zsums f l ==> zsums g l`,
  REWRITE_TAC[GSYM FUN_EQ_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent as a symmetric sum over Z.                                  *)
(* ------------------------------------------------------------------------- *)

let ZSUMS_COT = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> zsums (\n. inv(w + Cx(real_of_int n)))
                 (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CSIN_NZ_IMP) THEN
  SUBGOAL_THEN `~(Cx pi = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; PI_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(w = Cx(&0)) /\
    !m. ~(w + Cx(&m) = Cx(&0)) /\ ~(w - Cx(&m) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(Cx pi * w = Cx(&0))` THEN
      REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN MESON_TAC[];
      X_GEN_TAC `m:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(Cx pi = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx pi` o MATCH_MP SERIES_COMPLEX_LMUL o
    MATCH_MP COT_SERIES) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(zfold (\n. inv(w + Cx(real_of_int n))) sums
     (Cx pi * (ccos(Cx pi * w) / csin(Cx pi * w) - inv(Cx pi * w))))
    (from 1)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
    X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[zfold; ARITH_RULE `1 <= x ==> ~(x = 0)`] THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; CX_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    UNDISCH_TAC `~(Cx pi = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SUMS_OFFSET_REV)) THEN
  REWRITE_TAC[ARITH; LE_0; NUMSEG_SING; VSUM_SING; zfold] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_ADD_RID; zsums] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(w = Cx(&0))` THEN UNDISCH_TAC `~(Cx pi = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The cotangent on the upper half-plane as a q-series.                      *)
(* ------------------------------------------------------------------------- *)

let CSIN_PI_UHP_NZ = prove
 (`!w. w IN upper_halfplane ==> ~(csin(Cx pi * w) = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; CSIN_EQ_0] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[IM_MUL_CX; IM_CX] THEN
  MP_TAC PI_POS THEN UNDISCH_TAC `&0 < Im w` THEN
  REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC);;

let QNOME_1_EQ = prove
 (`!w. nome (&1) w = cexp(ii * (Cx pi * w)) pow 2`,
  GEN_TAC THEN REWRITE_TAC[nome; COMPLEX_POW_2; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_DIV_1] THEN CONV_TAC COMPLEX_RING);;

let NORM_QNOME_1_LT = prove
 (`!w. w IN upper_halfplane ==> norm(nome (&1) w) < &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `w:complex`] QNOME_IN_BALL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; IN_BALL_CX0]);;

let COT_QSERIES = prove
 (`!w. w IN upper_halfplane
       ==> Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) =
           --(Cx pi * ii) *
           (Cx(&1) + Cx(&2) * nome (&1) w / (Cx(&1) - nome (&1) w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORM_QNOME_1_LT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CSIN_PI_UHP_NZ) THEN
  SUBGOAL_THEN `~(nome (&1) w = Cx(&1))` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_CX; REAL_ABS_NUM]) THEN
    ASM_MESON_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  UNDISCH_TAC `~(csin(Cx pi * w) = Cx(&0))` THEN
  REWRITE_TAC[QNOME_1_EQ; ccos; csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * Cx pi * w` CEXP_NZ) THEN
  ABBREV_TAC `E = cexp(ii * Cx pi * w)` THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

let ZSUMS_COT_QSERIES = prove
 (`!w. w IN upper_halfplane
       ==> zsums (\n. inv(w + Cx(real_of_int n)))
                 (--(Cx pi * ii) *
                  (Cx(&1) + Cx(&2) * nome (&1) w / (Cx(&1) - nome (&1) w)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COT_QSERIES] THEN
  MATCH_MP_TAC ZSUMS_COT THEN ASM_SIMP_TAC[CSIN_PI_UHP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The q-series sum_{n>=1} n^k q^n and its derivative in w.                  *)
(* ------------------------------------------------------------------------- *)

let QSERIES_POW_SUMMABLE = prove
 (`!k z. norm z < &1 ==> summable (from 1) (\n. Cx(&n) pow k * z pow n)`,
  INDUCT_TAC THENL
   [SIMP_TAC[complex_pow; COMPLEX_MUL_LID; SUMMABLE_GP]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `r = (norm(z:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(z:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`from 1`; `\n. Cx(&n) pow k`; `r:real`; `Cx(&0)`]
    POWER_SERIES_AND_DERIVATIVE) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` (MP_TAC o SPEC `z:complex`))) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; IN_BALL_CX0] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[summable] THEN DISCH_TAC THEN EXISTS_TAC `z * g' z:complex` THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    MATCH_MP (ARITH_RULE `1 <= n ==> n = SUC(n - 1)`)) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC COMPLEX_RING);;

let qps = new_definition
 `qps k w = infsum (from 1) (\n. Cx(&n) pow k * nome (&1) w pow n)`;;

let QPS_SUMS = prove
 (`!k w. w IN upper_halfplane
         ==> ((\n. Cx(&n) pow k * nome (&1) w pow n) sums qps k w) (from 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qps; SUMS_INFSUM] THEN
  MATCH_MP_TAC QSERIES_POW_SUMMABLE THEN ASM_SIMP_TAC[NORM_QNOME_1_LT]);;

let HAS_COMPLEX_DERIVATIVE_QNOME_1 = prove
 (`!w. ((\w. nome (&1) w) has_complex_derivative
        (Cx(&2) * Cx pi * ii * nome (&1) w)) (at w)`,
  GEN_TAC THEN REWRITE_TAC[nome; COMPLEX_DIV_1] THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

let OPEN_QNOME_1_LT = prove
 (`!r. open {w | norm(nome (&1) w) < r}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w | norm(nome (&1) w) < r} =
                {w | nome (&1) w IN ball(Cx(&0),r)}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_BALL_CX0]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN REWRITE_TAC[OPEN_BALL] THEN
  GEN_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_QNOME_1]);;

let HAS_COMPLEX_DERIVATIVE_QPS = prove
 (`!k w. w IN upper_halfplane
         ==> ((\w. qps k w) has_complex_derivative
              (Cx(&2) * Cx pi * ii * qps (SUC k) w)) (at w)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q0 = nome (&1) w` THEN
  SUBGOAL_THEN `norm(q0:complex) < &1` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN ASM_SIMP_TAC[NORM_QNOME_1_LT]; ALL_TAC] THEN
  ABBREV_TAC `r = (norm(q0:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(q0:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`from 1`; `\n. Cx(&n) pow k`; `r:real`; `Cx(&0)`]
    POWER_SERIES_AND_DERIVATIVE) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN MATCH_MP_TAC QSERIES_POW_SUMMABLE THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `q0:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO; IN_BALL_CX0] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `{w | norm(nome (&1) w) < r}` OPEN_CONTAINS_BALL) THEN
  REWRITE_TAC[OPEN_QNOME_1_LT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `(g:complex->complex) o (\w. nome (&1) w)` THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; qps] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `nome (&1) u`) THEN
    SUBGOAL_THEN `norm(nome (&1) u) < r` ASSUME_TAC THENL
     [UNDISCH_TAC `ball(w:complex,d) SUBSET {w | norm (nome (&1) w) < r}` THEN
      REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[DIST_SYM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q0:complex`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. nome (&1) w`; `g:complex->complex`;
                 `Cx(&2) * Cx pi * ii * nome (&1) w`;
                     `(g':complex->complex) q0`;
                 `w:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_QNOME_1] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (f has_complex_derivative d) net
               ==> (f has_complex_derivative d') net`) THEN
  SUBGOAL_THEN `qps (SUC k) w = q0 * (g':complex->complex) q0` SUBST1_TAC THENL
   [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. Cx(&n) pow (SUC k) * nome (&1) w pow n`; `from 1`] THEN
  ASM_SIMP_TAC[QPS_SUMS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q0:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    MATCH_MP (ARITH_RULE `1 <= n ==> n = SUC(n - 1)`)) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Termwise differentiation of sum_{n in Z} (w+n)^(-k) on the upper *)
(* half-plane.                                                      *)
(* ------------------------------------------------------------------------- *)

let NORM_ADD_CX_NUM_GE = prove
 (`!y R n. norm y <= R /\ &2 * R + &2 <= &n
           ==> &n / &2 <= norm(y + Cx(&n)) /\ &n / &2 <= norm(y - Cx(&n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(Cx(&n)) = &n` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `norm(y:complex) <= R` THEN
  UNDISCH_TAC `&2 * R + &2 <= &n` THEN CONV_TAC NORM_ARITH);;

let INV_NORM_LE_2_DIV = prove
 (`!a:complex n. &0 < &n /\ &n / &2 <= norm a ==> inv(norm a) <= &2 / &n`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_DIV] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]);;

let LIP_TERM_BOUND = prove
 (`!k R y n. 1 <= k /\ norm y <= R /\ &2 * R + &2 <= &n
             ==> norm(zfold (\m. inv((y + Cx(real_of_int m)) pow k)) n) <=
                 (&8 * R + &8) * inv(&n pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R /\ &2 <= &n` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `y:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[zfold; int_of_num_th; int_neg_th; CX_NEG] THEN
  REWRITE_TAC[GSYM complex_sub] THEN
  MP_TAC(SPECL [`y:complex`; `R:real`; `n:num`] NORM_ADD_CX_NUM_GE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(y + Cx(&n) = Cx(&0)) /\ ~(y - Cx(&n) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(norm(y + Cx(&n))) <= &2 / &n /\
                inv(norm(y - Cx(&n))) <= &2 / &n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INV_NORM_LE_2_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[COMPLEX_POW_1] THEN
    SUBGOAL_THEN
     `inv(y + Cx(&n)) + inv(y - Cx(&n)) =
      Cx(&2) * y * inv(y + Cx(&n)) * inv(y - Cx(&n))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(y + Cx(&n) = Cx(&0))` THEN
      UNDISCH_TAC `~(y - Cx(&n) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * R * (&2 / &n) * (&2 / &n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE]];
      SUBGOAL_THEN `&2 * R * (&2 / &n) * (&2 / &n) = (&8 * R) * inv(&n pow 2)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_POW_2; REAL_LE_SQUARE] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:complex. &n / &2 <= norm a ==> norm(inv(a pow k)) <= &4 * inv(&n pow 2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv((&n / &2) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&n / &2) pow k` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_POW_DIV; REAL_INV_DIV] THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[REAL_MUL_SYM; REAL_LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&8 * inv(&n pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= &4 * t /\ norm(y:complex) <= &4 * t
      ==> norm(x + y) <= &8 * t`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POW_2; REAL_LE_SQUARE] THEN
    ASM_REAL_ARITH_TAC]);;

let HAS_COMPLEX_DERIVATIVE_INV_POW_SHIFT = prove
 (`!k c a. ~(a + c = Cx(&0))
           ==> ((\y. inv((y + c) pow k)) has_complex_derivative
                (--Cx(&k) * inv((a + c) pow (k + 1)))) (at a)`,
  REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
  ABBREV_TAC `z = a + c:complex` THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LZERO; COMPLEX_NEG_0; COMPLEX_DIV_1;
              COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
  TRY(CONV_TAC COMPLEX_RING THEN NO_TAC) THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `SUC m + 1 = SUC(SUC m)`; complex_pow] THEN
  SUBGOAL_THEN `~(z pow m = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let UHP_ADD_CX_NZ = prove
 (`!x r. x IN upper_halfplane ==> ~(x + Cx r = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[IM_ADD; IM_CX] THEN ASM_REAL_ARITH_TAC);;

let lip = new_definition
 `lip k w = zsum (\n. inv((w + Cx(real_of_int n)) pow k))`;;

let LIP_DERIVATIVE_GEN = prove
 (`!k w d. 1 <= k /\ &0 < d /\
           (!y m. y IN ball(w,d) ==> ~(y + Cx(real_of_int m) = Cx(&0)))
           ==> zsums (\n. inv((w + Cx(real_of_int n)) pow k)) (lip k w) /\
               zsums (\n. inv((w + Cx(real_of_int n)) pow (k + 1)))
                     (lip (k + 1) w) /\
               ((\w. lip k w) has_complex_derivative
                (--Cx(&k) * lip (k + 1) w)) (at w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `R = norm(w:complex) + d` THEN
  SUBGOAL_THEN `!y. y IN ball(w:complex,d) ==> norm y <= R` ASSUME_TAC THENL
   [X_GEN_TAC `y:complex` THEN REWRITE_TAC[IN_BALL] THEN
    UNDISCH_TAC `norm(w:complex) + d = R` THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&k) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n y. zfold (\m. inv((y + Cx(real_of_int m)) pow k)) n`;
    `\n y. zfold (\m. --Cx(&k) * inv((y + Cx(real_of_int m)) pow (k + 1))) n`;
    `ball(w:complex,d)`; `from 0`; `\n. (&8 * R + &8) * inv(&n pow 2)`]
   SERIES_AND_DERIVATIVE_COMPARISON) THEN
  REWRITE_TAC[OPEN_BALL; IN_FROM; LE_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `x:complex`] THEN DISCH_TAC THEN
      REWRITE_TAC[zfold] THEN ASM_CASES_TAC `n = 0` THEN
        ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INV_POW_SHIFT THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INV_POW_SHIFT THEN ASM_SIMP_TAC[]];
      EXISTS_TAC `lift(real_infsum (from 0)
                       (\n. (&8 * R + &8) * inv(&n pow 2)))` THEN
      REWRITE_TAC[GSYM REAL_SUMS; REAL_SUMS_INFSUM] THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
      MP_TAC(SPEC `&2 * R + &2` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC LIP_TERM_BOUND THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[CENTRE_IN_BALL] o SPEC `w:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN ball(w,d) ==> lip k y = (g:complex->complex) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN REWRITE_TAC[lip] THEN
    MATCH_MP_TAC ZSUM_UNIQUE THEN REWRITE_TAC[zsums] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:complex`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `zsums (\n. inv((w + Cx(real_of_int n)) pow (k + 1)))
          (inv(--Cx(&k)) * (g':complex->complex) w)`
  ASSUME_TAC THENL
   [REWRITE_TAC[zsums] THEN
    SUBGOAL_THEN
     `zfold (\n. inv((w + Cx(real_of_int n)) pow (k + 1))) =
      \n. inv(--Cx(&k)) *
          zfold (\m. --Cx(&k) * inv((w + Cx(real_of_int m)) pow (k + 1))) n`
    SUBST1_TAC THENL
     [REWRITE_TAC[ZFOLD_CMUL; FUN_EQ_THM; COMPLEX_MUL_ASSOC] THEN
      GEN_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_NEG_EQ_0;
                                COMPLEX_MUL_LID; ETA_AX];
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lip (k + 1) w = inv(--Cx(&k)) * (g':complex->complex) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[lip] THEN MATCH_MP_TAC ZSUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[zsums] THEN
    SUBGOAL_THEN `lip k w = (g:complex->complex) w` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
      RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL] THEN
    ASM_SMT_TAC[DIST_SYM];
    SUBGOAL_THEN `--Cx(&k) * inv(--Cx(&k)) * (g':complex->complex) w = g' w`
     SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RINV; COMPLEX_NEG_EQ_0; COMPLEX_MUL_LID];
      ASM_REWRITE_TAC[]]]);;
let BALL_IM_UHP = prove
 (`!w y. w IN upper_halfplane /\ y IN ball(w,Im w) ==> y IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IN_BALL; dist] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `w - y:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC);;

let LIP_DERIVATIVE = prove
 (`!k w. 1 <= k /\ w IN upper_halfplane
         ==> zsums (\n. inv((w + Cx(real_of_int n)) pow k)) (lip k w) /\
             zsums (\n. inv((w + Cx(real_of_int n)) pow (k + 1)))
                   (lip (k + 1) w) /\
             ((\w. lip k w) has_complex_derivative
              (--Cx(&k) * lip (k + 1) w)) (at w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LIP_DERIVATIVE_GEN THEN
  EXISTS_TAC `Im w` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC UHP_ADD_CX_NZ THEN
  MATCH_MP_TAC BALL_IM_UHP THEN EXISTS_TAC `w:complex` THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The Lipschitz formula.                                                    *)
(* ------------------------------------------------------------------------- *)

let QPS_0 = prove
 (`!w. w IN upper_halfplane
  ==> qps 0 w = nome (&1) w / (Cx(&1) - nome (&1) w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qps; complex_pow; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(SPECL [`1`; `nome (&1) w`] SUMS_GP) THEN
  ASM_SIMP_TAC[NORM_QNOME_1_LT; COMPLEX_POW_1]);;

let LIP_1 = prove
 (`!w. w IN upper_halfplane
       ==> lip 1 w = --(Cx pi * ii) - Cx(&2) * Cx pi * ii * qps 0 w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lip; COMPLEX_POW_1] THEN
  MATCH_MP_TAC ZSUM_UNIQUE THEN ASM_SIMP_TAC[QPS_0] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ZSUMS_COT_QSERIES) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let LIPSCHITZ_SUC = prove
 (`!m w. w IN upper_halfplane
         ==> lip (SUC m) w =
             (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
             (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) * qps m w`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH; FACT; COMPLEX_POW_1; COMPLEX_DIV_1; LIP_1] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[NOT_SUC; COMPLEX_ADD_LID] THEN
  SUBGOAL_THEN `~(Cx(&(SUC m)) = Cx(&0)) /\ ~(Cx(&(FACT m)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; NOT_SUC; FACT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`SUC m`; `w:complex`] LIP_DERIVATIVE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC m`;
                  ARITH_RULE `SUC m + 1 = SUC(SUC m)`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `((\w. lip (SUC m) w) has_complex_derivative
     ((--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
      Cx(&2) * Cx pi * ii * qps (SUC m) w)) (at w)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC
     `\w. (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
          (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) * qps m w` THEN
    EXISTS_TAC `Im w` THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_UPPER_HALFPLANE];
      X_GEN_TAC `y:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC BALL_IM_UHP THEN EXISTS_TAC `w:complex` THEN
      ASM_REWRITE_TAC[IN_BALL] THEN ASM_MESON_TAC[DIST_SYM];
      SUBGOAL_THEN
       `(--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
        Cx(&2) * Cx pi * ii * qps (SUC m) w =
        Cx(&0) + (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
                 (Cx(&2) * Cx pi * ii * qps (SUC m) w)`
      SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      MP_TAC(SPECL [`m:num`; `w:complex`] HAS_COMPLEX_DERIVATIVE_QPS) THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; CX_MUL; complex_pow] THEN
  UNDISCH_TAC `~(Cx(&(SUC m)) = Cx(&0))` THEN
  UNDISCH_TAC `~(Cx(&(FACT m)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let LIPSCHITZ = prove
 (`!k w. 2 <= k /\ w IN upper_halfplane
         ==> lip k w = (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
                       qps (k - 1) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. k = SUC m /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIPSCHITZ_SUC; SUC_SUB1; COMPLEX_ADD_LID]);;

let ZSUMS_LIPSCHITZ = prove
 (`!k w. 2 <= k /\ w IN upper_halfplane
         ==> zsums (\n. inv((w + Cx(real_of_int n)) pow k))
                   ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
                    qps (k - 1) w)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM LIPSCHITZ] THEN
  MP_TAC(SPECL [`k:num`; `w:complex`] LIP_DERIVATIVE) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> 1 <= k`]);;

(* ------------------------------------------------------------------------- *)
(* sum_{n in Z} (w+n)^(-2) = pi^2 / sin^2(pi w) away from the integers.      *)
(* ------------------------------------------------------------------------- *)

let CSIN_PI_NZ_SHIFT = prove
 (`!y m. ~(csin(Cx pi * y) = Cx(&0)) ==> ~(y + Cx(real_of_int m) = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[CSIN_EQ_0] THEN EXISTS_TAC `--real_of_int m` THEN
  SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
    (COMPLEX_RING `y + c = Cx(&0) ==> y = --c`)) THEN
  REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let OPEN_CSIN_PI_NZ = prove
 (`open {y | ~(csin(Cx pi * y) = Cx(&0))}`,
  REWRITE_TAC[SET_RULE
   `{y | ~(csin(Cx pi * y) = a)} = {y | csin(Cx pi * y) IN (:complex)
       DELETE a}`] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[OPEN_DELETE; OPEN_UNIV] THEN X_GEN_TAC `x:complex` THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
  EXISTS_TAC `ccos(Cx pi * x) * Cx pi` THEN COMPLEX_DIFF_TAC THEN
  CONV_TAC COMPLEX_RING);;

let LIP_2_COT = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> zsums (\n. inv((w + Cx(real_of_int n)) pow 2))
                 (Cx pi pow 2 / csin(Cx pi * w) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `{y | ~(csin(Cx pi * y) = Cx(&0))}` OPEN_CONTAINS_BALL) THEN
  REWRITE_TAC[OPEN_CSIN_PI_NZ; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`1`; `w:complex`; `d:real`] LIP_DERIVATIVE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CSIN_PI_NZ_SHIFT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lip 2 w = Cx pi pow 2 / csin(Cx pi * w) pow 2`
   (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `((\y. lip 1 y) has_complex_derivative
     (--(Cx pi pow 2 / csin(Cx pi * w) pow 2))) (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\y. Cx pi * ccos(Cx pi * y) / csin(Cx pi * y)`; `d:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[lip; COMPLEX_POW_1] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
      MATCH_MP_TAC ZSUMS_COT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_BALL] THEN ASM_MESON_TAC[DIST_SYM];
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `Cx pi * w` CSIN_CIRCLE) THEN
      UNDISCH_TAC `~(csin(Cx pi * w) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. lip 1 y`; `w:complex`;
                 `--Cx(&1) * lip 2 w`;
                 `--(Cx pi pow 2 / csin(Cx pi * w) pow 2)`]
    COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at w = 1/2 gives sum 1/(2n+1)^2 = pi^2/8, hence zeta(2).       *)
(* ------------------------------------------------------------------------- *)

let LIP_2_HALF = prove
 (`zsums (\n. inv((Cx(&1 / &2) + Cx(real_of_int n)) pow 2)) (Cx(pi pow 2))`,
  SUBGOAL_THEN `csin(Cx pi * Cx(&1 / &2)) = Cx(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_SIN] THEN
    REWRITE_TAC[REAL_ARITH `pi * &1 / &2 = pi / &2`; SIN_PI2];
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(&1 / &2)` LIP_2_COT) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_DIV_1; CX_POW]);;

let HALF_SHIFT_INV_SQUARE = prove
 (`!x. inv((Cx(&1 / &2) + Cx x) pow 2) = Cx(&4 * inv((&2 * x + &1) pow 2))`,
  GEN_TAC THEN REWRITE_TAC[GSYM CX_ADD; GSYM CX_POW; GSYM CX_INV; CX_INJ] THEN
  ASM_CASES_TAC `&2 * x + &1 = &0` THENL
   [SUBGOAL_THEN `&1 / &2 + x = &0` (fun th -> ASM_REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_INV_0; REAL_MUL_RZERO];
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]);;

let REAL_SUMMABLE_ODD_RECIP_SQUARES = prove
 (`real_summable (from 0) (\n. inv((&2 * &n + &1) pow 2))`,
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. inv(&n pow 2)` THEN
  SIMP_TAC[REAL_SUMMABLE_ZETA_INTEGER; LE_REFL] THEN
  EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(inv((&2 * &n + &1) pow 2)) = inv((&2 * &n + &1) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL; REAL_LE_INV_EQ; REAL_POW_2; REAL_LE_SQUARE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let ODD_RECIP_SQUARES = prove
 (`((\n. inv((&2 * &n + &1) pow 2)) real_sums (pi pow 2 / &8)) (from 0)`,
  MP_TAC REAL_SUMMABLE_ODD_RECIP_SQUARES THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  ABBREV_TAC `l = real_infsum (from 0) (\n. inv((&2 * &n + &1) pow 2))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. if n = 0 then &0 else inv((&2 * &n - &1) pow 2)) real_sums l)
    (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. if n = 0 then &0 else inv((&2 * &n - &1) pow 2)`;
                   `l:real`; `1`; `0`] REAL_SUMS_OFFSET_REV) THEN
    REWRITE_TAC[ARITH; NUMSEG_SING; SUM_SING; REAL_ADD_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM(REWRITE_RULE[ADD_CLAUSES]
      (SPECL [`1`; `a:num->real`; `l:real`; `0`] REAL_SUMS_REINDEX))] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[REAL_ARITH `&2 * (x + &1) - &1 = &2 * x + &1`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC LIP_2_HALF THEN REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN
   `zfold (\n. inv((Cx(&1 / &2) + Cx(real_of_int n)) pow 2)) =
    Cx o (\n. &4 * inv((&2 * &n + &1) pow 2) +
              &4 * (if n = 0 then &0 else inv((&2 * &n - &1) pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold; o_THM; HALF_SHIFT_INV_SQUARE] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; GSYM CX_ADD; CX_INJ] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_ARITH `&2 * --x + &1 = --(&2 * x - &1)`] THEN
    REWRITE_TAC[REAL_POW_NEG; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUMS_COMPLEX] THEN DISCH_TAC THEN
  SUBGOAL_THEN `pi pow 2 = &4 * l + &4 * l` MP_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_UNIQUE THEN MAP_EVERY EXISTS_TAC
     [`\n. &4 * inv((&2 * &n + &1) pow 2) +
           &4 * (if n = 0 then &0 else inv((&2 * &n - &1) pow 2))`;
      `from 0`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SERIES_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN SUBGOAL_THEN `pi pow 2 / &8 = l` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let EVEN_DIV2_REAL = prove
 (`!i. EVEN i ==> &i = &2 * &(i DIV 2)`,
  REWRITE_TAC[EVEN_MOD; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`i:num`; `2`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH] THEN ARITH_TAC);;

let ODD_DIV2_REAL = prove
 (`!i. ODD i ==> &i = &2 * &(i DIV 2) + &1`,
  REWRITE_TAC[ODD_MOD; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`i:num`; `2`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH] THEN ARITH_TAC);;

let ZETA_2 = prove
 (`((\n. inv(&n pow 2)) real_sums (pi pow 2 / &6)) (from 0)`,
  MP_TAC(SPECL [`0`; `2`] REAL_SUMMABLE_ZETA_INTEGER) THEN
  REWRITE_TAC[ARITH; GSYM REAL_SUMS_INFSUM] THEN
  ABBREV_TAC `z = real_infsum (from 0) (\n. inv(&n pow 2))` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\i. if EVEN i then inv(&i pow 2) else &0) real_sums (z / &4)) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. inv(&4) * inv(&n pow 2)`; `z / &4`; `0`]
      REAL_SERIES_EVEN) THEN
    REWRITE_TAC[ARITH] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `z / &4 = inv(&4) * z` SUBST1_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP EVEN_DIV2_REAL) THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_INV_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\i. if ODD i then inv(&i pow 2) else &0) real_sums (pi pow 2 / &8))
    (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. inv((&2 * &n + &1) pow 2)`; `pi pow 2 / &8`; `0`]
      REAL_SERIES_ODD) THEN
    REWRITE_TAC[ODD_RECIP_SQUARES; ARITH] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      REAL_SUMS_OFFSET_REV)) THEN
    REWRITE_TAC[ARITH; NUMSEG_SING; SUM_SING; REAL_ADD_RID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ODD_DIV2_REAL) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `z = z / &4 + pi pow 2 / &8` MP_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\n. inv(&n pow 2)`; `from 0`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\n. inv(&n pow 2)) =
      (\i. (if EVEN i then inv(&i pow 2) else &0) +
           (if ODD i then inv(&i pow 2) else &0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM NOT_EVEN] THEN GEN_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `z = pi pow 2 / &6` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums of absolutely summable families over arbitrary index sets. *)
(* ------------------------------------------------------------------------- *)

let USUMS_USUM = prove
 (`!s f:A->real^N. family_summable s f ==> (f family_sums (family_sum s f)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; family_sum] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPEC `{sum t (\x. norm((f:A->real^N) x)) | FINITE t /\ t SUBSET s}`
    SUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&0`; `{}:A->bool`] THEN
      REWRITE_TAC[SUM_CLAUSES; FINITE_EMPTY; EMPTY_SUBSET];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = sup {sum t (\x. norm((f:A->real^N) x)) | FINITE t /\ t SUBSET s}` THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ?t. FINITE t /\ t SUBSET s /\
            M - inv(&n + &1) < sum t (\x. norm((f:A->real^N) x))`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M - inv(&n + &1)`) THEN
    SUBGOAL_THEN `&0 < inv(&n + &1)` MP_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[REAL_NOT_LE; REAL_ARITH `&0 < e ==> ~(M <= M - e)`];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:num->A->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `v = \n. UNIONS (IMAGE (t:num->A->bool) (0..n))` THEN
  SUBGOAL_THEN
   `!n. FINITE((v:num->A->bool) n) /\ v n SUBSET s /\
        M - inv(&n + &1) < sum (v n) (\x. norm((f:A->real^N) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `FINITE((v:num->A->bool) n) /\ v n SUBSET s` STRIP_ASSUME_TAC
    THENL
     [EXPAND_TAC "v" THEN
      ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE;
                   UNIONS_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `sum ((t:num->A->bool) n) (\x. norm((f:A->real^N) x))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC(SET_RULE
     `(x:A) IN s ==> (f:A->B->bool) x SUBSET UNIONS(IMAGE f s)`) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (v:num->A->bool) m SUBSET v n`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t
      ==> UNIONS(IMAGE (f:A->B->bool) s) SUBSET UNIONS(IMAGE f t)`) THEN
    REWRITE_TAC[SUBSET_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u n. FINITE u /\ (v:num->A->bool) n SUBSET u /\ u SUBSET s
          ==> dist(vsum u (f:A->real^N),vsum (v n) f) <= inv(&n + &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[dist] THEN
    ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (u DIFF (v:num->A->bool) n)
        (\x. norm((f:A->real^N) x))` THEN
    ASM_SIMP_TAC[VSUM_NORM; FINITE_DIFF; SUM_DIFF] THEN
    MATCH_MP_TAC(REAL_ARITH `M - e < b /\ a <= M ==> a - b <= e`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?l. ((\n. vsum ((v:num->A->bool) n) (f:A->real^N)) --> l)
                    sequentially`
  MP_TAC THENL
   [REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e / &2` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N:num` THEN MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    REWRITE_TAC[GE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `inv(&N + &1) < e / &2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&N)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `!x y z:real^N d e. dist(x,z) <= d /\ dist(y,z) <= d /\ d < e / &2
                         ==> dist(x,y) < e`) THEN
    MAP_EVERY EXISTS_TAC
     [`vsum ((v:num->A->bool) N) (f:A->real^N)`; `inv(&N + &1)`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real^N` THEN DISCH_TAC THEN
  REWRITE_TAC[family_sums] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &2` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `inv(&N + &1) < e / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&N)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(v:num->A->bool) N` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `dist(vsum ((v:num->A->bool) N) (f:A->real^N),l) <=
    inv(&N + &1)`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[dist] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. vsum ((v:num->A->bool) n) (f:A->real^N) - vsum
      (v N) f` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST]; ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM dist] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `N:num`]) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `inv(&N + &1) < e / &2` THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The sum over a disjoint union, and a bound for the norm of the sum.       *)
(* ------------------------------------------------------------------------- *)

let USUMS_UNION = prove
 (`!s t f:A->real^N l m.
        DISJOINT s t /\ (f family_sums l) s /\ (f family_sums m) t
        ==> (f family_sums (l + m)) (s UNION t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t1 UNION t2:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum u (f:A->real^N) = vsum (u INTER s) f + vsum (u INTER t) f`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `u:A->bool = (u INTER s) UNION (u INTER t)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u INTER t:A->bool`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u INTER s:A->bool`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  CONV_TAC NORM_ARITH);;

let USUM_NORM_LE = prove
 (`!s f:A->real^N B.
        family_summable s f /\
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= B)
        ==> norm(family_sum s f) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[NORM_ARITH `norm(x:real^N) = dist(x,vec 0)`] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->real^N`; `{}:A->bool`] THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[DIST_0] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. norm((f:A->real^N) x))` THEN
  ASM_SIMP_TAC[VSUM_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Bridges to series over num and to zsums over Z.                           *)
(* ------------------------------------------------------------------------- *)

let USUM_SERIES = prove
 (`!s f:num->real^N. family_summable s f ==> (f sums (family_sum s f)) s`,
  MESON_TAC[FAMILY_SUMS_SERIES; USUMS_USUM]);;

let USUMMABLE_REAL_SUMMABLE = prove
 (`!s f:num->real^N g.
        real_summable s g /\ (!n. n IN s ==> norm(f n) <= g n)
        ==> family_summable s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC `real_infsum s g` THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `t:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `!n. n IN s ==> &0 <= (g:num->real) n` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:num->real^N) n)` THEN ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum (t:num->bool) (g:num->real)`
      THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum (s INTER (0..N))
      (g:num->real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_INTER_NUMSEG; SUBSET_INTER; IN_DIFF; IN_INTER] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_REWRITE_TAC[]]);;

let VSUM_ZFOLD = prove
 (`!f n. vsum (0..n) (zfold f) = vsum {i:int | abs i <= &n} f`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; VSUM_SING; zfold] THEN
    SUBGOAL_THEN `{i:int | abs i <= &0} = {&0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN INT_ARITH_TAC;
      REWRITE_TAC[VSUM_SING]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `{i:int | abs i <= &(SUC n)} =
    &(SUC n) INSERT --(&(SUC n)) INSERT {i | abs i <= &n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_INT_ABS_LE] THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `~(&n + &1:int = --(&n + &1))`;
              INT_ARITH `~(abs(&n + &1:int) <= &n)`;
              INT_ARITH `~(abs(--(&n + &1):int) <= &n)`] THEN
  REWRITE_TAC[zfold; NOT_SUC; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[VECTOR_ADD_AC]);;

let USUMS_ZSUMS = prove
 (`!f l. (f family_sums l) (:int) ==> zsums f l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[family_sums; zsums; sums; LIM_SEQUENTIALLY; FROM_0; INTER_UNIV;
              VSUM_ZFOLD; SUBSET_UNIV] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o MATCH_MP FINITE_INT_BOUNDED) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INT_ABS_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&N:int` THEN
  ASM_SIMP_TAC[INT_OF_NUM_LE]);;

let USUM_ZSUM = prove
 (`!f. family_summable (:int) f ==> zsums f (family_sum (:int) f)`,
  MESON_TAC[USUMS_ZSUMS; USUMS_USUM]);;

the_interface := mf_analysis_saved_interface;;
