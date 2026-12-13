(* ========================================================================= *)
(* Delta = q eta^24 over Z. Power series over Z are                          *)
(* coefficient sequences num->real with integer values (rpowser_mul,         *)
(* rpowser_pow), mapped to C by Cx.                                          *)
(*                                                                           *)
(*   dedekind_eta_unit: the coefficients of prod_(n>=1) (1 - X^n), the k-th  *)
(*   coefficient of the finite products eta_partial m for any m >= k         *)
(*   (ETA_PARTIAL_STABLE); integers (DEDEKIND_ETA_UNIT_INTEGER).             *)
(*                                                                           *)
(*   DEDEKIND_ETA_UNIT_SUMS: for |w| < 1, sum_k eta_k w^k = cexp(ldelta w)   *)
(*   = prod (1 - w^n).                                                       *)
(*                                                                           *)
(*   QCOEFF_DELTA_ETA: the q-coefficients of Delta are those of X eta^24.    *)
(*                                                                           *)
(*   QCOEFF_E4_SIGMA and QCOEFF_E6_SIGMA: E4 = 1 + 240 sum sigma_3(n)        *)
(*   q^n and                                                                 *)
(*   E6 = 1 - 504 sum sigma_5(n) q^n.                                        *)
(*                                                                           *)
(* Proofs. eta_partial (m + 1) = (1 - X^(m+1)) eta_partial m changes only    *)
(* the coefficients of degree > m (ETA_PARTIAL_STEP), and vanishes above     *)
(* m^2. As polynomials the finite products are prod_(n<=m) (1 - w^n)         *)
(* (ETA_PARTIAL_EVAL), which tend to cexp(ldelta w) (CEXP_LDELTA_PRODUCT);   *)
(* the coefficients of degree > M of the M-th product contribute at most     *)
(* (|w|/r)^(M+1) exp(r/(1-r)) for |w| < r < 1 (ETA_PARTIAL_ABS_BOUND,        *)
(* ETA_UNIT_TAIL_BOUND). Then QEXP1_MUL gives the 24th power, and Delta / q  *)
(* = cexp(ldelta q)^24 with QEXP1_DELTA_DIV_Q. The coefficients of q j       *)
(* (integers, 1, 744, 196884, ...) are QJ_COEFF_SMALL and JINV_QEXPANSION of *)
(* mf_jexpansion.ml.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "FLT/mf_jexpansion.ml";;
let mf_etaunit_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Power series over Z as coefficient sequences, and the Dedekind eta unit   *)
(* prod_(n>=1) (1 - X^n): the coefficients of the finite products            *)
(* eta_partial m stabilize, and dedekind_eta_unit k is the k-th of them.     *)
(* ------------------------------------------------------------------------- *)

let rpowser_mul = new_definition
 `rpowser_mul (a:num->real) b = \n. sum (0..n) (\i. a i * b (n - i))`;;

let rpowser_pow = define
 `rpowser_pow (a:num->real) 0 = (\n. if n = 0 then &1 else &0) /\
  rpowser_pow a (SUC k) = rpowser_mul a (rpowser_pow a k)`;;

let eta_partial = define
 `eta_partial 0 = (\n. if n = 0 then &1 else &0) /\
  eta_partial (SUC m) =
    rpowser_mul (eta_partial m)
      (\n. if n = 0 then &1 else if n = SUC m then -- &1 else &0)`;;

let dedekind_eta_unit = new_definition
 `dedekind_eta_unit k = eta_partial k k`;;

let ETA_PARTIAL_STEP = prove
 (`!m n. eta_partial (SUC m) n =
         eta_partial m n -
         (if SUC m <= n then eta_partial m (n - SUC m) else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eta_partial; rpowser_mul] THEN
  TRANS_TAC EQ_TRANS
   `sum (0..n) (\i. (if i = n then eta_partial m n else &0) -
                    (if SUC m <= n
                     then (if i = n - SUC m then eta_partial m (n - SUC m)
                           else &0)
                     else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:num = n` THEN
    ASM_REWRITE_TAC[SUB_REFL; REAL_MUL_RID] THENL
     [SUBGOAL_THEN `~(SUC m <= n /\ n = n - SUC m)` ASSUME_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n - i = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `SUC m <= n /\ i = n - SUC m` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `n - (n - SUC m) = SUC m` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[NOT_SUC] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `~(n - i = SUC m)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_RZERO] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_REFL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_REFL] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[SUM_SUB_NUMSEG; SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SUM_0] THEN
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let ETA_PARTIAL_STABLE = prove
 (`!m k. k <= m ==> eta_partial m k = dedekind_eta_unit k`,
  SUBGOAL_THEN `!d k. eta_partial (k + d) k = eta_partial k k` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ETA_PARTIAL_STEP] THEN
    GEN_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM MP_TAC THEN ARITH_TAC; REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN REWRITE_TAC[dedekind_eta_unit] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m - k:num`; `k:num`]) THEN
    SUBGOAL_THEN `k + m - k = (m:num)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The finite products as polynomials: evaluation, and the bound sum         *)
(* |coefficient| r^k <= prod (1 + r^n) <= exp(r / (1 - r)).                  *)
(* ------------------------------------------------------------------------- *)

let VSUM_SHIFT_COND = prove
 (`!f:num->complex p N.
        vsum (0..N) (\k. if p <= k then f(k - p) else Cx(&0)) =
        if p <= N then vsum (0..N - p) f else Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; VSUM_SING; LE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SUB_0; NUMSEG_SING; VSUM_SING];
    ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0]] THEN
  ASM_CASES_TAC `p:num <= N` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p <= SUC N /\ SUC N - p = SUC(N - p)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0]];
    ASM_CASES_TAC `p = SUC N` THENL
     [ASM_REWRITE_TAC[LE_REFL; SUB_REFL; NUMSEG_SING; VSUM_SING] THEN
      REWRITE_TAC[COMPLEX_ADD_LID];
      SUBGOAL_THEN `~(p <= SUC N)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[COMPLEX_ADD_LID]]]]);;

let SUM_SHIFT_COND = prove
 (`!f:num->real p N.
        sum (0..N) (\k. if p <= k then f(k - p) else &0) =
        if p <= N then sum (0..N - p) f else &0`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; SUM_SING; LE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SUB_0; NUMSEG_SING; SUM_SING];
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0]] THEN
  ASM_CASES_TAC `p:num <= N` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p <= SUC N /\ SUC N - p = SUC(N - p)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0]];
    ASM_CASES_TAC `p = SUC N` THENL
     [ASM_REWRITE_TAC[LE_REFL; SUB_REFL; NUMSEG_SING; SUM_SING] THEN
      REWRITE_TAC[REAL_ADD_LID];
      SUBGOAL_THEN `~(p <= SUC N)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[REAL_ADD_LID]]]]);;

let ETA_PARTIAL_EVAL = prove
 (`!m N w. m * m <= N
           ==> vsum (0..N) (\k. Cx(eta_partial m k) * w pow k) =
               cproduct (1..m) (\n. Cx(&1) - w pow n)`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ] THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; eta_partial; complex_pow] THEN
    REWRITE_TAC[COMPLEX_MUL_LID; ADD_CLAUSES] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_ADD_RID] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    SIMP_TAC[IN_NUMSEG; ARITH_RULE `1 <= i ==> ~(i = 0)`; COMPLEX_MUL_LZERO;
             COMPLEX_VEC_0];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m * m <= N /\ SUC m <= N /\ m * m <= N - SUC m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC m * SUC m <= N` THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ETA_PARTIAL_STEP; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
  REWRITE_TAC[VSUM_SUB_NUMSEG] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `vsum (0..N) (\k. Cx(if SUC m <= k then eta_partial m (k - SUC m)
                       else &0) * w pow k) =
    vsum (0..N) (\k. if SUC m <= k
                     then (\j. w pow SUC m * (Cx(eta_partial m j) * w pow j))
                          (k - SUC m)
                     else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `SUC m <= k ==> k = SUC m + (k - SUC m)`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [th]) THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VSUM_SHIFT_COND] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  CONV_TAC COMPLEX_RING);;

let ETA_PARTIAL_ABS_BOUND = prove
 (`!m N r. &0 <= r /\ m * m <= N
           ==> sum (0..N) (\k. abs(eta_partial m k) * r pow k) <=
               product (1..m) (\n. &1 + r pow n)`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_EQ] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; eta_partial; real_pow] THEN
    REWRITE_TAC[REAL_ABS_NUM; REAL_MUL_LID; ADD_CLAUSES] THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> &1 + x <= &1`) THEN
    MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `1 <= i ==> ~(i = 0)`; REAL_ABS_NUM; REAL_MUL_LZERO];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m * m <= N /\ SUC m <= N /\ m * m <= N - SUC m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC m * SUC m <= N` THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum (0..N) (\k. abs(eta_partial m k) * r pow k) +
    sum (0..N) (\k. if SUC m <= k
                    then (\j. r pow SUC m * (abs(eta_partial m j) * r pow j))
                         (k - SUC m)
                    else &0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[ETA_PARTIAL_STEP] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `(r:real) pow k = r pow SUC m * r pow (k - SUC m)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`r:real`; `SUC m`] REAL_POW_LE) THEN
      MP_TAC(SPECL [`r:real`; `k - SUC m`] REAL_POW_LE) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(r:real) pow SUC m`,`A:real`) THEN
      SPEC_TAC(`(r:real) pow (k - SUC m)`,`B:real`) THEN
      SPEC_TAC(`eta_partial m k`,`x:real`) THEN
      SPEC_TAC(`eta_partial m (k - SUC m)`,`y:real`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(abs x + abs y) * (A * B)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= b`) THEN CONV_TAC REAL_RING];
      REWRITE_TAC[REAL_SUB_RZERO; REAL_ADD_RID; REAL_LE_REFL]];
    ASM_REWRITE_TAC[SUM_SHIFT_COND; SUM_LMUL] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`N:num`; `r:real`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`N - SUC m`; `r:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`r:real`; `SUC m`] REAL_POW_LE) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(r:real) pow SUC m`,`A:real`) THEN
    SPEC_TAC(`product (1..m) (\n. &1 + r pow n)`,`P:real`) THEN
    SPEC_TAC(`sum (0..N - SUC m) (\j. abs (eta_partial m j) * r pow j)`,
             `S2:real`) THEN
    SPEC_TAC(`sum (0..N) (\k. abs (eta_partial m k) * r pow k)`,`S1:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `A * S2 <= A * P` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `S1 <= P:real` THEN CONV_TAC REAL_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The analytic sum: for |w| < 1 the finite products tend to cexp(ldelta w), *)
(* and so does the series of the eta unit (tail bound).                      *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_ONE_PLUS_POW_BOUND = prove
 (`!m r. &0 <= r /\ r < &1
         ==> product (1..m) (\n. &1 + r pow n) <= exp(r / (&1 - r))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(sum (1..m) (\n. (r:real) pow n))` THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_EXP_SUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:real`; `n:num`] REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE; SUM_GP] THEN
    SUBGOAL_THEN `&0 < &1 - r /\ ~(r = &1)` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_1] THEN
      MP_TAC(SPECL [`r:real`; `SUC m`] REAL_POW_LE) THEN
      ASM_REAL_ARITH_TAC]]);;

let CEXP_LDELTA_PRODUCT = prove
 (`!w. norm w < &1
       ==> ((\m. cproduct (1..m) (\n. Cx(&1) - w pow n)) --> cexp(ldelta w))
           sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LDELTA_DERIVATIVE) THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPEC `cexp` LIM_CONTINUOUS_FUNCTION) o
   CONJ (SPEC `ldelta w` CONTINUOUS_AT_CEXP)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN SIMP_TAC[CEXP_VSUM; FINITE_NUMSEG] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN MATCH_MP_TAC CEXP_CLOG THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(&1 = x)`) THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
  ASM_ARITH_TAC);;

let ETA_UNIT_TAIL_BOUND = prove
 (`!w r M. norm w < r /\ r < &1
           ==> norm(cproduct (1..M) (\n. Cx(&1) - w pow n) -
                    vsum (0..M) (\k. Cx(dedekind_eta_unit k) * w pow k)) <=
               exp(r / (&1 - r)) * (norm w / r) pow (M + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `(M:num) * M`; `w:complex`] ETA_PARTIAL_EVAL) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `p = (M:num) * M - M` THEN
  SUBGOAL_THEN `(M:num) * M = M + p` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN MP_TAC(SPEC `M:num` LE_SQUARE_REFL) THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_ADD_SPLIT; LE_0] THEN
  SUBGOAL_THEN
   `vsum (0..M) (\k. Cx(eta_partial M k) * w pow k) =
    vsum (0..M) (\k. Cx(dedekind_eta_unit k) * w pow k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[ETA_PARTIAL_STABLE];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum (M + 1..M + p) (\k. abs(eta_partial M k) * r pow k *
                            (norm(w:complex) / r) pow (M + 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `norm(w:complex) = r * (norm w / r)` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_LT_IMP_LE];
    REWRITE_TAC[REAL_MUL_ASSOC; SUM_RMUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN
      ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE]] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (0..M + p) (\k. abs(eta_partial M k) * r pow k)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[SUM_ADD_SPLIT; LE_0] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> y <= x + (y:real)`) THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `product (1..M) (\n. &1 + r pow n)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ETA_PARTIAL_ABS_BOUND THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
        MATCH_MP_TAC PRODUCT_ONE_PLUS_POW_BOUND THEN ASM_REAL_ARITH_TAC]]]);;

let DEDEKIND_ETA_UNIT_SUMS = prove
 (`!w. norm w < &1
       ==> ((\k. Cx(dedekind_eta_unit k) * w pow k) sums cexp(ldelta w))
           (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  ABBREV_TAC `r = (&1 + norm(w:complex)) / &2` THEN
  SUBGOAL_THEN `norm(w:complex) < r /\ r < &1 /\ &0 < r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM THEN
  EXISTS_TAC `\M. cproduct (1..M) (\n. Cx(&1) - w pow n)` THEN
  ASM_SIMP_TAC[CEXP_LDELTA_PRODUCT; COMPLEX_VEC_0] THEN
  MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
  EXISTS_TAC
   `\M. Cx(exp(r / (&1 - r))) * Cx(norm(w:complex) / r) pow (M + 1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `0` THEN
    X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_POW] THEN
    SUBGOAL_THEN `abs(exp(r / (&1 - r))) = exp(r / (&1 - r)) /\
                  abs(norm(w:complex) / r) = norm w / r`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[REAL_ABS_REFL; REAL_EXP_POS_LE] THEN
      ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC ETA_UNIT_TAIL_BOUND THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_POWN THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `&0 <= norm(w:complex) / r /\ norm w / r < &1` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE;
                   REAL_LT_LDIV_EQ; REAL_MUL_LID];
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion identities: Delta = q eta^24 coefficientwise, with        *)
(* integer coefficients, and the q-expansions of E4 and E6.                  *)
(* ------------------------------------------------------------------------- *)

let RPOWSER_POW_1 = prove
 (`!a. rpowser_pow a 1 = a`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ONE] THEN
  REWRITE_TAC[rpowser_pow; rpowser_mul; FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN
  TRANS_TAC EQ_TRANS `sum (0..n) (\i. if i = n then a n else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `i:num = n` THEN
    ASM_REWRITE_TAC[SUB_REFL; REAL_MUL_RID] THEN
    SUBGOAL_THEN `~(n - i = 0)`
     (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]]);;

let QEXP1_ETA_UNIT = prove
 (`qexp1 (\z. cexp(ldelta(nome (&1) z))) /\
   qcoefficient (&1) (\z. cexp(ldelta(nome (&1) z))) =
   \k. Cx(dedekind_eta_unit k)`,
  SUBGOAL_THEN `qcoefficient (&1) (\z. cexp(ldelta(nome (&1) z))) =
                \k. Cx(dedekind_eta_unit k)` ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_ETA_UNIT_SUMS THEN
    ASM_SIMP_TAC[NORM_QNOME_1_LT];
    ASM_REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DEDEKIND_ETA_UNIT_SUMS THEN ASM_SIMP_TAC[NORM_QNOME_1_LT]]);;

let QEXP1_ETA_UNIT_POW = prove
 (`!n. 1 <= n
       ==> qexp1 (\z. cexp(ldelta(nome (&1) z)) pow n) /\
           qcoefficient (&1) (\z. cexp(ldelta(nome (&1) z)) pow n) =
           \k. Cx(rpowser_pow dedekind_eta_unit n k)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[GSYM(num_CONV `1`); RPOWSER_POW_1; COMPLEX_POW_1] THEN
    REWRITE_TAC[ETA_AX; QEXP1_ETA_UNIT];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`\z. cexp(ldelta(nome (&1) z))`;
                 `\z. cexp(ldelta(nome (&1) z)) pow n`] QEXP1_MUL) THEN
  ASM_REWRITE_TAC[QEXP1_ETA_UNIT] THEN
  REWRITE_TAC[GSYM complex_pow] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rpowser_pow; rpowser_mul; FUN_EQ_THM; GSYM CX_MUL; VSUM_CX]);;

let QCOEFF_DELTA_ETA = prove
 (`!n. qcoefficient (&1) modular_discriminant n =
       Cx(if n = 0 then &0 else rpowser_pow dedekind_eta_unit 24 (n - 1))`,
  GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[QCOEFF_DELTA_0_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z) =
    qcoefficient (&1) (\z. cexp(ldelta(nome (&1) z)) pow 24)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_LDELTA; CEXP_N] THEN
    MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `24` QEXP1_ETA_UNIT_POW) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CONJUNCT2 QEXP1_DELTA_DIV_Q] THEN
  DISCH_THEN(MP_TAC o C AP_THM `n - 1`) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUB_ADD; LE_1; rtau]);;

let ETA_PARTIAL_INTEGER = prove
 (`!m k. integer(eta_partial m k)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[eta_partial] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[INTEGER_CLOSED];
    ASM_REWRITE_TAC[ETA_PARTIAL_STEP] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let DEDEKIND_ETA_UNIT_INTEGER = prove
 (`!k. integer(dedekind_eta_unit k)`,
  REWRITE_TAC[dedekind_eta_unit; ETA_PARTIAL_INTEGER]);;

let RPOWSER_POW_INTEGER = prove
 (`!a. (!k. integer(a k)) ==> !n k. integer(rpowser_pow a n k)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[rpowser_pow; rpowser_mul] THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
    GEN_TAC THEN MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let QCOEFF_E4_SIGMA = prove
 (`!n. qcoefficient (&1) (eisenstein_e 4) n =
       Cx(if n = 0 then &1 else &240 * &(divisor_sum 3 n))`,
  GEN_TAC THEN SIMP_TAC[QCOEFF_EISNORM; ARITH; EISNCOEFF_4_8] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let QCOEFF_E6_SIGMA = prove
 (`!n. qcoefficient (&1) (eisenstein_e 6) n =
       Cx(if n = 0 then &1 else --(&504 * &(divisor_sum 5 n)))`,
  GEN_TAC THEN SIMP_TAC[QCOEFF_EISNORM; ARITH; EISNCOEFF_6] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CX_NEG]);;
the_interface := mf_etaunit_saved_interface;;
