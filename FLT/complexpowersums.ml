(* ========================================================================= *)
(* Complex power sums and products: equal power sums give equal products,    *)
(* and equal products of (1 - a_i^N) for all N >= 1 give equal counts of     *)
(* each nonzero value.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "Library/products.ml";;

(* ------------------------------------------------------------------------- *)
(* Equal power sums give equal products                                      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POWER_SUMS_EQ_IMP_PRODUCT_EQ =
  let MC184_POWSUM_PROD_INV = prove
   (`!n (a:num->complex) b.
          (!N. 1 <= N
               ==> vsum (1..n) (\i. a i pow N) = vsum (1..n) (\i. b i pow N))
          ==> !s. FINITE s
                  ==> !k. vsum (1..n) (\i. a i pow k * cproduct s (\u. a i -
                    u)) =
                          vsum (1..n) (\i. b i pow k * cproduct s (\u. b i -
                            u))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!N. vsum (1..n) (\i. (a:num->complex) i pow N) = vsum (1..n) (\i. b i pow
       N)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `N = 0` THEN ASM_SIMP_TAC[complex_pow; LE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:complex) u P k. x pow k * ((x - u) * P) =
                          x pow (k + 1) * P - u * (x pow k * P)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_RID]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; VSUM_COMPLEX_LMUL]) in
  let MC184_POWSUM_COUNT_EQ = prove
   (`!n (a:num->complex) b.
          (!N. 1 <= N
               ==> vsum (1..n) (\i. a i pow N) = vsum (1..n) (\i. b i pow N))
          ==> !v. CARD {i | i IN 1..n /\ a i = v} =
                  CARD {i | i IN 1..n /\ b i = v}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `v:complex` THEN
    ABBREV_TAC `V = IMAGE (a:num->complex) (1..n) UNION IMAGE b (1..n)` THEN
    SUBGOAL_THEN `FINITE(V:complex->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (a:num->complex) (1..n) SUBSET V /\
      IMAGE (b:num->complex) (1..n) SUBSET V`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "V" THEN SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `C = cproduct (V DELETE v) (\u:complex. v - u)` THEN
    SUBGOAL_THEN `~(C = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE] THEN
      REWRITE_TAC[IN_DELETE; COMPLEX_SUB_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:num->complex.
          IMAGE c (1..n) SUBSET V
          ==> vsum (1..n) (\i. c i pow 0 * cproduct (V DELETE v) (\u. c i - u))
            =
              Cx(&(CARD {i | i IN 1..n /\ c i = v})) * C`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum (1..n) (\i. if (c:num->complex) i = v then (C:complex) else vec
         0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
        ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE] THEN
        EXISTS_TAC `(c:num->complex) i` THEN
        ASM_SIMP_TAC[IN_DELETE; COMPLEX_SUB_REFL];
        REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
        SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG; COMPLEX_CMUL]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MC184_POWSUM_PROD_INV) THEN
    DISCH_THEN(MP_TAC o SPEC `V DELETE (v:complex)`) THEN
    ASM_REWRITE_TAC[FINITE_DELETE] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_SIMP_TAC[COMPLEX_EQ_MUL_RCANCEL; CX_INJ; REAL_OF_NUM_EQ]) in
  let MC184_CPRODUCT_FIBRES = prove
   (`!n (a:num->complex) V z.
          FINITE V /\ IMAGE a (1..n) SUBSET V
          ==> cproduct (1..n) (\i. z - a i) =
              cproduct V (\v. (z - v) pow CARD {i | i IN 1..n /\ a i = v})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`a:num->complex`; `\i. (z:complex) - (a:num->complex) i`; `1..n`]
     (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_COMPLEX_MUL)) THEN
    REWRITE_TAC[FINITE_NUMSEG; GSYM cproduct] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct (IMAGE (a:num->complex) (1..n))
               (\v. (z - v) pow CARD {i | i IN 1..n /\ a i = v})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `cproduct {i | i IN 1..n /\ (a:num->complex) i = v} (\i. z - v)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_ELIM_THM];
        SIMP_TAC[CPRODUCT_CONST; FINITE_RESTRICT; FINITE_NUMSEG]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `{i | i IN 1..n /\ (a:num->complex) i = v} = {}`
      SUBST1_TAC THENL
       [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES; complex_pow]]]) in
  prove
   (`!n (a:num->complex) b.
          (!N. 1 <= N
               ==> vsum (1..n) (\i. a i pow N) = vsum (1..n) (\i. b i pow N))
          ==> !z. cproduct (1..n) (\i. z - a i) = cproduct (1..n) (\i. z - b
            i)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
    ABBREV_TAC `V = IMAGE (a:num->complex) (1..n) UNION IMAGE b (1..n)` THEN
    SUBGOAL_THEN `FINITE(V:complex->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (a:num->complex) (1..n) SUBSET V /\
      IMAGE (b:num->complex) (1..n) SUBSET V`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "V" THEN SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `b:num->complex`; `V:complex->bool`; `z:complex`]
      MC184_CPRODUCT_FIBRES) THEN
    MP_TAC(ISPECL [`n:num`; `a:num->complex`; `V:complex->bool`; `z:complex`]
      MC184_CPRODUCT_FIBRES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `v:complex` o MATCH_MP MC184_POWSUM_COUNT_EQ) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Equal power sums give equal products of (1 - a_i)                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POWER_SUMS_EQ_IMP_ONE_SUB_PRODUCTS_EQ =
  let MC190_PAD = prove
   (`!m N (f:num->complex).
       m <= N
       ==> (!r. 1 <= r
                ==> vsum (1..N) (\i. (if i <= m then f i else Cx(&0)) pow r) =
                    vsum (1..m) (\i. f i pow r)) /\
           cproduct (1..N) (\i. Cx(&1) - (if i <= m then f i else Cx(&0))) =
           cproduct (1..m) (\i. Cx(&1) - f i)`,
    REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum (1..m) (\i. (if i <= m then (f:num->complex) i else Cx(&0)) pow
         r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `~(i:num <= m) /\ ~(r:num = 0)` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[COMPLEX_POW_ZERO; COMPLEX_VEC_0]];
        MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[]];
      TRANS_TAC EQ_TRANS
       `cproduct (1..m)
          (\i. Cx(&1) - (if i <= m then (f:num->complex) i else Cx(&0)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_SUPERSET THEN REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `~(i:num <= m)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; CONV_TAC COMPLEX_RING];
        MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_NUMSEG]]]) in
  prove
   (`!m n (a:num->complex) b.
     (!r. 1 <= r
          ==> vsum (1..m) (\i. a i pow r) = vsum (1..n) (\i. b i pow r))
     ==> cproduct (1..m) (\i. Cx(&1) - a i) =
         cproduct (1..n) (\i. Cx(&1) - b i)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:num`; `m + n:num`; `a:num->complex`] MC190_PAD) THEN
    MP_TAC(ISPECL [`n:num`; `m + n:num`; `b:num->complex`] MC190_PAD) THEN
    REWRITE_TAC[LE_ADD; LE_ADDR] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL
     [`m + n:num`; `\i. if i <= m then (a:num->complex) i else Cx(&0)`;
      `\i. if i <= n then (b:num->complex) i else Cx(&0)`]
     COMPLEX_POWER_SUMS_EQ_IMP_PRODUCT_EQ) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN REWRITE_TAC[]]);;
