(* ========================================================================= *)
(* Divisors of degree one on curves over finite fields (F. K. Schmidt).      *)
(*                                                                           *)
(* CURVE_DIVISOR_DEGREE_ONE_EXISTS.                                          *)
(*                                                                           *)
(* Route: q = #k. The place degrees have a least common divisor d realized   *)
(* by a divisor D0 of degree d (C2_LEAST_DEGREE). Let B m count the          *)
(* effective divisors of degree d * m, and A n those of degree n on the      *)
(* constant field extension of degree d (CURVE_CONSTANT_EXTENSION_OF_FINITE, *)
(* FLT/curveconstfieldext.ml), whose constant field has q^d elements. Both   *)
(* satisfy the recursions of the zeta function with the same coefficients M  *)
(* (the places of k of degree dividing d * s): d m B m = sum M s B(m - s)    *)
(* (C2_B_SEQ) and n A n = sum M s A(n - s) (C2_A_SEQ), so A is the d-fold    *)
(* convolution power of B. B m >= c (q^d)^m (C2_LOWER, from D0 and           *)
(* CURVE_EFFECTIVE_DIVISORS_CARD) and A n <= K (q^d)^n (C2_UPPER), so        *)
(* d = 1 (C2_CORE): a d-fold power with d >= 2 grows faster.                 *)
(*                                                                           *)
(* No new constants. The file needs FLT/curveconstfieldext.ml,               *)
(* FLT/curveconstdiff.ml and FLT/curvepic0finite.ml.                         *)
(* ========================================================================= *)

needs "FLT/curveconstfieldext.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curvepic0finite.ml";;

(* ------------------------------------------------------------------------- *)
(* Divisors of degree one (F. K. Schmidt)                                    *)
(* ------------------------------------------------------------------------- *)

(* A curve over a finite field with constants k has a divisor of degree one. *)
let CURVE_DIVISOR_DEGREE_ONE_EXISTS =
  let C2_ALG_CONSTANTS = prove
   (`!k l (h:A->B) y.
          field_extension (k,l) h /\ curve_over (k,l) h /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          algebraic_over (k,l) h y
          ==> y IN IMAGE h (ring_carrier k)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[curve_lspace; DEST_FRAG_0; INT_ADD_RID; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER]; DISJ2_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      VALUATION_SUBRING_ALGEBRAIC_IN) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[CURVE_PLACE_IMP]) in
  let C2_SUM_TRIANGLE = prove
   (`!(f:num->num->real) n.
          sum(0..n) (\i. sum(0..i) (\j. f i j)) =
          sum(0..n) (\j. sum(j..n) (\i. f i j))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `!i. i IN 0..n
          ==> sum(0..i) (\j. (f:num->num->real) i j) =
              sum(0..n) (\j. if j <= i then f i j else &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j IN 0..n
          ==> sum(j..n) (\i. (f:num->num->real) i j) =
              sum(0..n) (\i. if j <= i then f i j else &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..n) (\i. sum(0..n) (\j. if j <= i then (f:num->num->real) i j
                                    else &0))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]) in
  let C2_CONV_ASSOC = prove
   (`!(a:num->real) b c n.
          sum(0..n) (\i. sum(0..i) (\j. a j * b(i - j)) * c(n - i)) =
          sum(0..n) (\j. a j * sum(0..n-j) (\t. b t * c((n - j) - t)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    REWRITE_TAC[C2_SUM_TRIANGLE] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_OFFSET_0] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    REWRITE_TAC[ADD_SUB; ARITH_RULE `(n:num) - (t + j) = (n - j) - t`]) in
  let C2_CONV_COMM = prove
   (`!(a:num->real) b n.
          sum(0..n) (\i. a i * b(n - i)) = sum(0..n) (\i. b i * a(n - i))`,
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [SUM_REFLECT] THEN
    REWRITE_TAC[LT; SUB_0] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n ==> n - (n - i) = i`] THEN
    REWRITE_TAC[REAL_MUL_SYM]) in
  let C2_EU_CONV = prove
   (`!(a:num->real) b n.
          &n * sum(0..n) (\i. a i * b(n - i)) =
          sum(0..n) (\i. (&i * a i) * b(n - i)) +
          sum(0..n) (\i. a i * (&(n - i) * b(n - i)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN REAL_ARITH_TAC) in
  let C2_CONV_POWER_STEP = prove
   (`!(B:num->real) M P d k.
          (!m. &d * &m * B m = sum(0..m) (\s. M s * B(m - s))) /\
          (!m. &d * &m * P m = &k * sum(0..m) (\s. M s * P(m - s)))
          ==> !m. &d * &m * sum(0..m) (\i. B i * P(m - i)) =
                  (&k + &1) *
                  sum(0..m) (\s. M s * sum(0..m-s) (\i. B i * P((m - s) - i)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "p")) THEN
    X_GEN_TAC `m:num` THEN
    REWRITE_TAC[C2_EU_CONV; REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..m) (\i. sum(0..i) (\s. (M:num->real) s * B(i - s)) * P(m - i)) +
      sum(0..m) (\i. (B:num->real) i *
                     (&k * sum(0..m-i) (\s. M s * P((m - i) - s))))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THENL
       [USE_THEN "b" (SUBST1_TAC o SYM o SPEC `i:num`) THEN REAL_ARITH_TAC;
        USE_THEN "p" (SUBST1_TAC o SYM o SPEC `m - i:num`) THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. (B:num->real) i * (&k * sum(0..m-i) (\s. M s * P((m - i) - s))) =
          &k * (B i * sum(0..m-i) (\s. M s * P((m - i) - s)))`
     (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL; GSYM C2_CONV_ASSOC] THEN
    SUBGOAL_THEN
     `!i. sum(0..i) (\j. (B:num->real) j * M(i - j)) =
          sum(0..i) (\j. M j * B(i - j))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC C2_CONV_COMM; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_RING `(x:real) = y /\ z = y ==> x + k * z = (k + &1) * y`)
      THEN
    CONJ_TAC THEN REFL_TAC) in
  let C2_CONV_POWER = prove
   (`!(B:num->real) M d.
          (!m. &d * &m * B m = sum(0..m) (\s. M s * B(m - s)))
          ==> !k m. &d * &m *
                    ITER k (\x n. sum(0..n) (\i. B i * x(n - i)))
                           (\n. if n = 0 then &1 else &0) m =
                    &k * sum(0..m)
                         (\s. M s * ITER k (\x n. sum(0..n) (\i. B i * x(n -
                           i)))
                                           (\n. if n = 0 then &1 else &0) (m -
                                             s))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[ITER; REAL_MUL_LZERO] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
      REWRITE_TAC[ITER; GSYM REAL_OF_NUM_SUC] THEN
      MATCH_MP_TAC C2_CONV_POWER_STEP THEN ASM_REWRITE_TAC[]]) in
  let C2_CONV_UNIQUE = prove
   (`!(M:num->real) X Y.
          M 0 = &0 /\ X 0 = Y 0 /\
          (!m. &m * X m = sum(0..m) (\s. M s * X(m - s))) /\
          (!m. &m * Y m = sum(0..m) (\s. M s * Y(m - s)))
          ==> X = Y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&n * (X:num->real) n = &n * Y n` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ]] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; ADD_CLAUSES] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC) in
  let C2_ITER_MONO = prove
   (`!B:num->real.
          (!n. &0 <= B n) /\ B 0 = &1
          ==> !k n. &0 <= ITER k (\x n. sum(0..n) (\i. B i * x(n - i)))
                                 (\n. if n = 0 then &1 else &0) n /\
                    ITER k (\x n. sum(0..n) (\i. B i * x(n - i)))
                           (\n. if n = 0 then &1 else &0) 0 = &1 /\
                    ITER k (\x n. sum(0..n) (\i. B i * x(n - i)))
                           (\n. if n = 0 then &1 else &0) n <=
                    ITER (SUC k) (\x n. sum(0..n) (\i. B i * x(n - i)))
                           (\n. if n = 0 then &1 else &0) n`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!X:num->real n. (!m. &0 <= X m)
          ==> X n <= sum(0..n) (\i. B i * X(n - i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
      ASM_REWRITE_TAC[SUB_0; REAL_MUL_LID; REAL_LE_ADDR] THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X:num->real n. (!m. &0 <= X m)
          ==> &0 <= sum(0..n) (\i. B i * X(n - i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k n. &0 <= ITER k (\x n. sum(0..n) (\i. (B:num->real) i * x(n - i)))
                         (\n. if n = 0 then &1 else &0) n /\
            ITER k (\x n. sum(0..n) (\i. B i * x(n - i)))
                   (\n. if n = 0 then &1 else &0) 0 = &1`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
       [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS];
        GEN_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[SUM_SING_NUMSEG; SUB_0; REAL_MUL_LID]]];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let C2_CONV_LOWER = prove
   (`!(B:num->real) c R N.
          (!n. &0 <= B n) /\ &0 <= c /\ &0 <= R /\
          (!m. N <= m ==> c * R pow m <= B m)
          ==> !m. 2 * N <= m
                  ==> &((m + 1) - 2 * N) * ((c:real) pow 2 * R pow m) <=
                      sum(0..m) (\i. B i * B(m - i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(N..m-N) (\i. (B:num->real) i * B(m - i))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(m + 1) - 2 * N = (m - N + 1) - N` SUBST1_TAC THENL
       [UNDISCH_TAC `2 * N <= m` THEN ARITH_TAC;
        REWRITE_TAC[GSYM SUM_CONST_NUMSEG]] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(c:real) pow 2 * R pow m = (c * R pow i) * (c * R pow (m - i))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `(m:num) = i + (m - i)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
        THENL [UNDISCH_TAC `(i:num) <= m - N` THEN ARITH_TAC;
               REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_RING];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`(N:num) <= i`; `(i:num) <= m - N`;
        `2 * (N:num) <= m`] THEN ARITH_TAC;
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_DIFF] THEN
      CONJ_TAC THENL [ARITH_TAC; REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[REAL_LE_MUL]]]) in
  let C2_CORE = prove
   (`!(B:num->real) A M d c R K N.
          (!n. &0 <= B n) /\ B 0 = &1 /\ A 0 = &1 /\ M 0 = &0 /\ ~(d = 0) /\
          (!m. &d * &m * B m = sum(0..m) (\s. M s * B(m - s))) /\
          (!m. &m * A m = sum(0..m) (\s. M s * A(m - s))) /\
          &0 < c /\ &0 < R /\
          (!m. N <= m ==> c * R pow m <= B m) /\
          (!m. N <= m ==> A m <= K * R pow m)
          ==> d = 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(A:num->real) = ITER d (\x n. sum(0..n) (\i. (B:num->real) i * x(n - i)))
                           (\n. if n = 0 then &1 else &0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC C2_CONV_UNIQUE THEN EXISTS_TAC `M:num->real` THEN
      MP_TAC(SPEC `B:num->real` C2_ITER_MONO) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(SPECL [`B:num->real`; `M:num->real`; `d:num`] C2_CONV_POWER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
      ASM_REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. sum(0..n) (\i. (B:num->real) i * (if n - i = 0 then &1 else &0)) =
          B n`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      TRANS_TAC EQ_TRANS `sum(0..n) (\i. if i = n then (B:num->real) n else &0)`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN ASM_CASES_TAC `i:num = n` THEN
        ASM_REWRITE_TAC[SUB_REFL; REAL_MUL_RID] THEN
        SUBGOAL_THEN `~(n - i = 0)` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO])
          THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j n. (B:num->real) n <=
            ITER (SUC j) (\x n. sum(0..n) (\i. B i * x(n - i)))
                         (\n. if n = 0 then &1 else &0) n`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[ITER; REAL_LE_REFL];
        GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `ITER (SUC j) (\x n. sum(0..n) (\i. (B:num->real) i * x(n - i)))
                       (\n. if n = 0 then &1 else &0) n` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `B:num->real` C2_ITER_MONO) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    ASM_CASES_TAC `d = 1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!m. 2 * N <= m
          ==> &((m + 1) - 2 * N) * ((c:real) pow 2 * R pow m) <= K * R pow m`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum(0..m) (\i. (B:num->real) i * B(m - i))` THEN CONJ_TAC
        THENL
       [MP_TAC(SPECL [`B:num->real`; `c:real`; `R:real`; `N:num`]
          C2_CONV_LOWER) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(A:num->real) m` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [th])
         THEN
        SUBGOAL_THEN `d = SUC(SUC(d - 2))` SUBST1_TAC THENL
         [ASM_ARITH_TAC;
          GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [CONJUNCT2 ITER] THEN
          BETA_TAC] THEN
        MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPEC `(K:real) / c pow 2` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    DISCH_THEN(MP_TAC o SPEC `2 * N + n + 1`) THEN
    REWRITE_TAC[ARITH_RULE `2 * N <= 2 * N + n + 1`;
                ARITH_RULE `((2 * N + n + 1) + 1) - 2 * N = n + 2`] THEN
    SUBGOAL_THEN `&0 < (R:real) pow (2 * N + n + 1) /\ &0 < (c:real) pow 2`
      MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    UNDISCH_TAC `(K:real) / c pow 2 <= &n` THEN
    SPEC_TAC(`(R:real) pow (2 * N + n + 1)`, `r:real`) THEN
    SPEC_TAC(`(c:real) pow 2`, `e:real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `&0 < (e:real)` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ASM_CASES_TAC `&0 < (r:real)` THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC) in
  let C2_NSUM_REINDEX = prove
   (`!f d m. ~(d = 0) /\ (!r. ~(d divides r) ==> f r = 0)
             ==> nsum(1..d*m) f = nsum(1..m) (\s. f(d*s))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `nsum (IMAGE (\s. d*s) (1..m)) f` THEN CONJ_TAC THENL
    [MATCH_MP_TAC NSUM_SUPERSET THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; IN_IMAGE] THEN CONJ_TAC
       THENL
     [X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`;
        MULT_EQ_0] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `r:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
        THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN EXISTS_TAC `s:num` THEN
        REWRITE_TAC[] THEN
      UNDISCH_TAC `1 <= (d:num) * s` THEN UNDISCH_TAC `(d:num) * s <= d * m`
        THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`;
        MULT_EQ_0] THEN
      ARITH_TAC];
     MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `nsum (1..m) (f o (\s. d*s))` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_IMAGE THEN ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN
       MESON_TAC[];
      REWRITE_TAC[o_DEF]]]) in
  let C2_REALIFY = prove
   (`!X N c. (!n. c * n * X n = nsum(1..n) (\r. N r * X(n - r)))
             ==> (!n. &c * &n * &(X n) =
                      sum(0..n) (\s. (if s = 0 then &0 else &(N s)) * &(X(n -
                        s))))`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_OF_NUM_SUM_NUMSEG] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `1 <= s ==> ~(s = 0)`]) in
  let C2_B_REC_PURE = prove
   (`!A P d. ~(d = 0) /\ (!e. ~(P e = 0) ==> d divides e) /\
             (!n. n * A n = nsum(1..n) (\r. nsum {e | e divides r} (\e. e * P e)
               * A(n - r)))
             ==> !m. &d * &m * &(A(d * m)) =
                     sum(0..m) (\s. (if s = 0 then &0
                                     else &(nsum {e | e divides d * s} (\e. e *
                                       P e))) *
                                    &(A(d * (m - s))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\m. (A:num->num)(d * m)`;
       `\s. nsum {e | e divides d * s} (\e. e * (P:num->num) e)`;
      `d:num`] C2_REALIFY)) THEN
    X_GEN_TAC `m:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `d * m:num`) THEN
    REWRITE_TAC[MULT_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) C2_NSUM_REINDEX o lhand o snd) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
     REWRITE_TAC[MULT_EQ_0] THEN DISJ1_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
     REWRITE_TAC[IN_ELIM_THM; MULT_EQ_0] THEN X_GEN_TAC `e:num` THEN DISCH_TAC
       THEN
     DISJ2_TAC THEN ASM_MESON_TAC[DIVIDES_TRANS];
     DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NSUM_EQ_NUMSEG THEN SIMP_TAC[LEFT_SUB_DISTRIB]) in
  let C2_GEN_TOWER = prove
   (`!(l:B ring) (k':C ring) (l':D ring) (k'':E ring) (l'':F ring) h' h'' i' j
     j'.
      ring_homomorphism (l',l'') j' /\
      IMAGE h' (ring_carrier k') SUBSET ring_carrier l' /\
      IMAGE j (ring_carrier l) SUBSET ring_carrier l' /\
      IMAGE h'' (ring_carrier k'') SUBSET ring_carrier l'' /\
      IMAGE j' (ring_carrier l') SUBSET ring_carrier l'' /\
      IMAGE i' (ring_carrier k') SUBSET ring_carrier k'' /\
      (!c. c IN ring_carrier k' ==> j' (h' c) = h'' (i' c)) /\
      subring_generated l' (IMAGE h' (ring_carrier k') UNION IMAGE j
        (ring_carrier l)) = l' /\
      subring_generated l'' (IMAGE h'' (ring_carrier k'') UNION IMAGE j'
        (ring_carrier l')) = l''
      ==> subring_generated l''
            (IMAGE (j' o j) (ring_carrier l) UNION IMAGE h'' (ring_carrier k''))
              = l''`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `S = IMAGE ((j':D->F) o (j:B->D)) (ring_carrier l) UNION
                    IMAGE (h'':E->F) (ring_carrier k'')` THEN
    SUBGOAL_THEN `(S:F->bool) SUBSET ring_carrier(subring_generated l'' S)`
      ASSUME_TAC THENL
    [MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN EXPAND_TAC "S"
      THEN
     REWRITE_TAC[UNION_SUBSET; IMAGE_o] THEN ASM SET_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
      `IMAGE (j':D->F) (ring_carrier l') SUBSET ring_carrier(subring_generated
      l'' S)`
    ASSUME_TAC THENL
    [SUBST1_TAC(SYM(ASSUME `subring_generated (l':D ring)
       (IMAGE (h':C->D) (ring_carrier k') UNION IMAGE (j:B->D) (ring_carrier l))
         = l'`)) THEN
     MP_TAC(ISPECL [`l':D ring`; `l'':F ring`; `j':D->F`;
       `IMAGE (h':C->D) (ring_carrier k') UNION IMAGE (j:B->D) (ring_carrier
         l)`]
       SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[UNION_SUBSET]; DISCH_THEN(SUBST1_TAC o
       SYM)] THEN
     MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
       REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
     MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `S:F->bool` THEN
       ASM_REWRITE_TAC[] THEN
     EXPAND_TAC "S" THEN REWRITE_TAC[IMAGE_UNION; IMAGE_o; UNION_SUBSET] THEN
       ASM SET_TAC[];
     ALL_TAC] THEN
    REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(ASSUME
      `subring_generated (l'':F ring)
       (IMAGE (h'':E->F) (ring_carrier k'') UNION IMAGE (j':D->F) (ring_carrier
         l')) = l''`)] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `S:F->bool` THEN ASM_REWRITE_TAC[]
      THEN
    EXPAND_TAC "S" THEN SET_TAC[]) in
  let C2_FE_HOM = prove
   (`!r r' (f:A->B). field_extension (r,r') f
         ==> field r /\ field r' /\ ring_homomorphism (r,r') f /\
             IMAGE f (ring_carrier r) SUBSET ring_carrier r'`,
    REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; ring_monomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_homomorphism]) in
  let C2_NN_TOWER_GEN = prove
   (`!(k:A ring) (l:B ring) h (k':C ring) (l':D ring) i h' j (k'':E ring) (l'':F
     ring) i' h'' j'.
      field_extension (k,l) h /\ curve_over (k,l) h /\
      curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
      field_extension (k,k') i /\ field_extension (k',l') h' /\ field_extension
        (l,l') j /\
      (!c. c IN ring_carrier k ==> j (h c) = h' (i c)) /\ curve_over (k',l') h'
        /\
      subring_generated l' (IMAGE h' (ring_carrier k') UNION IMAGE j
        (ring_carrier l)) = l' /\
      curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
      field_extension (k',k'') i' /\ FINITE (ring_carrier k'') /\
      field_extension (k'',l'') h'' /\ field_extension (l',l'') j' /\
      (!c. c IN ring_carrier k' ==> j' (h' c) = h'' (i' c)) /\
      subring_generated l'' (IMAGE h'' (ring_carrier k'') UNION IMAGE j'
        (ring_carrier l')) = l''
      ==> nsum {e | e divides extension_degree (k',k'') i'}
            (\e. e * CARD {v | curve_place (k',l') h' v /\ curve_place_degree
              (k',l') h' v = e}) =
          nsum {e | e divides extension_degree (k,k') i * extension_degree
            (k',k'') i'}
            (\e. e * CARD {v | curve_place (k,l) h v /\ curve_place_degree (k,l)
              h v = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `k'':E ring`; `l'':F ring`;
      `h':C->D`; `h'':E->F`;
                   `i':C->E`; `j':D->F`]
                     CURVE_CONSTANT_EXTENSION_RATIONAL_PLACES_COUNT_GEN) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[CURVE_OVER_IMP] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[];
       ASM_SMT_TAC[C2_ALG_CONSTANTS]];
     DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    ASM_SIMP_TAC[GSYM EXTENSION_DEGREE_TOWER_LAW] THEN
    MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_RATIONAL_PLACES_COUNT_GEN THEN
    EXISTS_TAC `(j':D->F) o (j:B->D)` THEN REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SMT_TAC[FIELD_EXTENSION_TRANS];
     ASM_SMT_TAC[FIELD_EXTENSION_TRANS];
     REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[C2_FE_HOM; SUBSET; FUN_IN_IMAGE];
     ASM_REWRITE_TAC[]; ASM_SMT_TAC[CURVE_OVER_IMP];
     MATCH_MP_TAC C2_GEN_TOWER THEN
     MAP_EVERY EXISTS_TAC [`k':C ring`; `l':D ring`; `h':C->D`; `i':C->E`] THEN
     ASM_SIMP_TAC[C2_FE_HOM];
     ASM_SMT_TAC[C2_ALG_CONSTANTS]]) in
  let C2_NN_TOWER = prove
   (`!(k:A ring) (l:B ring) h (k':C ring) (l':D ring) i h' j s.
      field_extension (k,l) h /\ curve_over (k,l) h /\
      curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
      field_extension (k,k') i /\ FINITE (ring_carrier k') /\
      field_extension (k',l') h' /\ field_extension (l,l') j /\
      (!c. c IN ring_carrier k ==> j (h c) = h' (i c)) /\ curve_over (k',l') h'
        /\
      finitely_generated_extension (k',l') h' /\
      subring_generated l' (IMAGE h' (ring_carrier k') UNION IMAGE j
        (ring_carrier l)) = l' /\
      curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\ ~(s = 0)
      ==> nsum {e | e divides s}
            (\e. e * CARD {v | curve_place (k',l') h' v /\ curve_place_degree
              (k',l') h' v = e}) =
          nsum {e | e divides extension_degree (k,k') i * s}
            (\e. e * CARD {v | curve_place (k,l) h v /\ curve_place_degree (k,l)
              h v = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `s:num`]
      CURVE_CONSTANT_EXTENSION_OF_FINITE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[C2_FE_HOM]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let vs = fst(strip_exists(concl th)) in
      let ws = map2 (fun v n -> mk_var(n,type_of v)) vs ["k''"; "l''"; "i'";
        "h''"; "j'"] in
      REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC th THEN
      MP_TAC(ISPECL ([`k:A ring`; `l:B ring`; `h:A->B`; `k':C ring`;
        `l':D ring`; `i:A->C`;
                      `h':C->D`; `j:B->D`] @ ws) C2_NN_TOWER_GEN)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]) in
  let C2_EFF_ZERO_CARD = prove
   (`!k l (h:A->B). curve_over (k,l) h
       ==> CARD {d | d IN group_carrier (free_abelian_group {w | curve_place
         (k,l) h w}) /\
                     (!w. &0 <= dest_frag d w) /\ curve_divisor_degree (k,l) h d
                       = &0} = 1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(MESON[CARD_SING]
      `!(s:X->bool) a. s = {a} ==> CARD s = 1`) THEN
    W(fun (asl,w) -> EXISTS_TAC (mk_mconst("frag_0", type_of(fst(dest_exists
      w))))) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN GEN_TAC THEN EQ_TAC THENL
    [STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; DEST_FRAG_0; FUN_EQ_THM] THEN GEN_TAC
      THEN
     FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FREE_ABELIAN_GROUP; frag_support;
       SUBSET; IN_ELIM_THM] o
       check (fun th -> can (term_match [] `(a:X) IN group_carrier g`) (concl
         th))) THEN
     MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] (SPECL [`k:A ring`; `l:B ring`;
       `h:A->B`]
       CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO))
       (CONJUNCT2(MATCH_MP CURVE_OVER_IMP (ASSUME
         `curve_over (k,l) (h:A->B)`)))) THEN
     DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_MESON_TAC[];
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0; INT_LE_REFL;
       FREE_ABELIAN_GROUP;
                 FRAG_SUPPORT_0; EMPTY_SUBSET; IN_ELIM_THM]]) in
  let C2_LOWER_ARITH = prove
   (`!q hc g n a. 2 <= q /\ 1 <= hc /\ g <= n /\
       (q - 1) * a = hc * (q EXP ((n + 1) - g) - 1)
       ==> inv(&2 * &q pow g) * &q pow n <= (&a:real)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `2 <= q` THEN REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `(g:num) <= n` THEN REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `((g + e) + 1) - g = SUC e /\ (2 + r) - 1 = 1 + r`
      (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(2 + r) EXP e <= a` ASSUME_TAC THENL
     [SUBGOAL_THEN `~((2 + r) EXP e = 0)` MP_TAC THENL
       [REWRITE_TAC[EXP_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(1 + r) * a = hc * ((2 + r) EXP SUC e - 1)` THEN
        REWRITE_TAC[EXP] THEN
      SPEC_TAC(`(2 + r) EXP e`,`Q:num`) THEN GEN_TAC THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o REWRITE_RULE[ARITH_RULE `~(Q = 0) <=> 1 <= Q`;
        LE_EXISTS]) THEN
      DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `(2 + r) * (1 + t) - 1 = 1 + 2 * t + r + r * t` SUBST_ALL_TAC
        THENL
       [REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
         ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(1 + r) * a <= (1 + r) * t` MP_TAC THENL
       [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `1 * (1 + 2 * t + r + r * t) <= hc * (1 + 2 * t + r + r * t)`
        MP_TAC THENL
       [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
        ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&(2 + r):real) pow e` THEN CONJ_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]] THEN
    SUBGOAL_THEN `&0 < (&(2 + r):real) pow g /\ &0 <= (&(2 + r):real) pow e`
      MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE] THEN
      REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`(&(2 + r):real) pow e`,`y:real`) THEN
      SPEC_TAC(`(&(2 + r):real) pow g`,`x:real`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `inv(&2 * (x:real)) * (x * y) = y / &2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (x:real)` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC])
       in
  let C2_LOWER = prove
   (`!k l (h:A->B) D0 d.
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       D0 IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h D0 = &d /\ ~(d = 0)
       ==> ?c N. &0 < (c:real) /\
                 !m. N <= m
                     ==> c * (&(CARD(ring_carrier k)) pow d) pow m <=
                         &(CARD {D | D IN group_carrier
                                         (free_abelian_group {w | curve_place
                                           (k,l) h w}) /\
                                     (!w. &0 <= dest_frag D w) /\
                                     curve_divisor_degree (k,l) h D = &(d *
                                       m)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_NONTRIVIAL; C2_FE_HOM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`{ring_0 k:A,ring_1 k}`; `ring_carrier k:A->bool`]
        CARD_SUBSET) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `1 <= CARD(group_carrier(curve_pic0 (k,l) (h:A->B)))`
      ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_FINITE) THEN
      ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_EFFECTIVE_DIVISORS_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC)
      THEN
    EXISTS_TAC
      `inv(&2 * &(CARD(ring_carrier(k:A ring))) pow curve_genus (k,l)
           (h:A->B)):real`
      THEN
    EXISTS_TAC `N:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT] THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW_POW] THEN
    MATCH_MP_TAC C2_LOWER_ARITH THEN
    EXISTS_TAC `CARD(group_carrier(curve_pic0 (k,l) (h:A->B)))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `m <= d * m <=> 1 * m <= d * m`; LE_MULT_RCANCEL]
        THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o SPEC `d * m:num`) THEN
      CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `m <= d * m <=> 1 * m <= d * m`; LE_MULT_RCANCEL]
        THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `frag_cmul (&m) (D0:(B->bool)frag)` THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_OF_NUM_MUL] THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[MULT_SYM]] THEN
    UNDISCH_TAC
      `D0 IN group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B)
      w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS]) in
  let C2_UPPER = prove
   (`!k l (h:A->B).
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
       ==> ?(K:real) N. !n. N <= n
                     ==> &(CARD {D | D IN group_carrier
                                         (free_abelian_group {w | curve_place
                                           (k,l) h w}) /\
                                     (!w. &0 <= dest_frag D w) /\
                                     curve_divisor_degree (k,l) h D = &n}) <=
                         K * &(CARD(ring_carrier k)) pow n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
       [ASM_MESON_TAC[FIELD_NONTRIVIAL; C2_FE_HOM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`{ring_0 k:A,ring_1 k}`; `ring_carrier k:A->bool`]
        CARD_SUBSET) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!q hc e n a. 2 <= q /\ e <= n + 1
                   ==> (q - 1) * a = hc * (q EXP e - 1) ==> a <= (hc * q) * q
                     EXP n`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(q - 1) * a` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `1 * a <= (q - 1) * a ==> a <= (q - 1) * a`)
         THEN
        MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[GSYM MULT_ASSOC; GSYM(CONJUNCT2 EXP)] THEN
      MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `q EXP e` THEN
      CONJ_TAC THENL [ARITH_TAC; REWRITE_TAC[LE_EXP]] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_EFFECTIVE_DIVISORS_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC)
      THEN
    EXISTS_TAC `(&(CARD(group_carrier(curve_pic0 (k,l) (h:A->B)))):real) *
                &(CARD(ring_carrier(k:A ring)))` THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    ASM_CASES_TAC `?D:(B->bool)frag. D IN group_carrier
       (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
       curve_divisor_degree (k,l) h D = &n` THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IMP_IMP] o SPEC `n:num` o
        check (fun th -> can (term_match [] `!n:num. N <= n ==> P n`) (concl
          th))) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
        THEN
      ARITH_TAC;
      MATCH_MP_TAC(ARITH_RULE `x = 0 ==> x <= y`) THEN
      MATCH_MP_TAC(MESON[CARD_CLAUSES] `!s:X->bool. s = {} ==> CARD s = 0`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[]])
        in
  let C2_LEAST_DEGREE = prove
   (`!k l (h:A->B).
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h
       ==> ?d D0. ~(d = 0) /\
                  D0 IN group_carrier (free_abelian_group {w | curve_place (k,l)
                    h w}) /\
                  curve_divisor_degree (k,l) h D0 = &d /\
                  !v. curve_place (k,l) h v ==> d divides curve_place_degree
                    (k,l) h v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?w0:B->bool. curve_place (k,l) (h:A->B) w0` STRIP_ASSUME_TAC
      THENL
     [SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
       [ASM_MESON_TAC[C2_FE_HOM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
      ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC CURVE_PLACE_EXISTS_FUNCTION_FIELD THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n. ~(n = 0) /\
       ?D. D IN group_carrier (free_abelian_group {w | curve_place (k,l)
         (h:A->B) w}) /\
           curve_divisor_degree (k,l) h D = &n` MP_TAC THENL
     [EXISTS_TAC `curve_place_degree (k,l) (h:A->B) w0` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
      EXISTS_TAC `frag_of (w0:B->bool)` THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF; FREE_ABELIAN_GROUP; IN_ELIM_THM;
                  FRAG_SUPPORT_OF; SING_SUBSET] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `D0:(B->bool)frag`
        STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `D0:(B->bool)frag`] THEN ASM_REWRITE_TAC[]
      THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `curve_place_degree (k,l) (h:A->B) v MOD d`)
      THEN
    ASM_SIMP_TAC[DIVISION; DIVIDES_MOD] THEN
    MATCH_MP_TAC(TAUT `q ==> ~(~p /\ q) ==> p`) THEN
    EXISTS_TAC `frag_sub (frag_of v)
      (frag_cmul (&(curve_place_degree (k,l) (h:A->B) v DIV d):int)
        (D0:(B->bool)frag))` THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL;
                    CURVE_DIVISOR_DEGREE_OF] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `D0 IN group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B)
       w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`frag_of (v:B->bool)`;
        `frag_cmul (&(curve_place_degree (k,l) (h:A->B) v DIV d):int)
          (D0:(B->bool)frag)`] FRAG_SUPPORT_SUB) THEN
      MP_TAC(ISPECL [`&(curve_place_degree (k,l) (h:A->B) v DIV d):int`;
        `D0:(B->bool)frag`]
        FRAG_SUPPORT_CMUL) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      MP_TAC(SPECL [`curve_place_degree (k,l) (h:A->B) v`; `d:num`] DIVISION)
        THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
        [CONJUNCT1 th]) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC])
        in
  let C2_B_SEQ = prove
   (`!k l (h:A->B) d.
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\ ~(d = 0) /\
       (!v. curve_place (k,l) h v ==> d divides curve_place_degree (k,l) h v)
       ==> !m. &d * &m *
               &(CARD {D | D IN group_carrier (free_abelian_group {w |
                 curve_place (k,l) h w}) /\
                           (!w. &0 <= dest_frag D w) /\
                           curve_divisor_degree (k,l) h D = &(d * m)}) =
               sum(0..m) (\s. (if s = 0 then &0 else
                     &(nsum {e | e divides d * s}
                         (\e. e * CARD {v | curve_place (k,l) h v /\
                                            curve_place_degree (k,l) h v = e})))
                                              *
                   &(CARD {D | D IN group_carrier
                                  (free_abelian_group {w | curve_place (k,l) h
                                    w}) /\
                               (!w. &0 <= dest_frag D w) /\
                               curve_divisor_degree (k,l) h D = &(d * (m -
                                 s))}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\n. CARD {D | D IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
                         /\
                     (!w. &0 <= dest_frag D w) /\
                     curve_divisor_degree (k,l) h D = &n}`;
      `\e. CARD {v | curve_place (k,l) (h:A->B) v /\ curve_place_degree (k,l) h
        v = e}`;
      `d:num`] C2_B_REC_PURE)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[CARD_CLAUSES] `!s:X->bool. s = {} ==> CARD s = 0`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      X_GEN_TAC `n:num` THEN MATCH_MP_TAC
        CURVE_EFFECTIVE_DIVISORS_COUNT_RECURSION THEN
      ASM_REWRITE_TAC[]]) in
  let C2_A_SEQ = prove
   (`!(k:A ring) (l:B ring) h (k':C ring) (l':D ring) i h' j.
      field_extension (k,l) h /\ curve_over (k,l) h /\
      curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
      field_extension (k,k') i /\ FINITE (ring_carrier k') /\
      field_extension (k',l') h' /\ field_extension (l,l') j /\
      (!c. c IN ring_carrier k ==> j (h c) = h' (i c)) /\ curve_over (k',l') h'
        /\
      finitely_generated_extension (k',l') h' /\
      subring_generated l' (IMAGE h' (ring_carrier k') UNION IMAGE j
        (ring_carrier l)) = l' /\
      curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k')
      ==> !n. &1 * &n *
              &(CARD {D | D IN group_carrier (free_abelian_group {w |
                curve_place (k',l') h' w}) /\
                          (!w. &0 <= dest_frag D w) /\ curve_divisor_degree
                            (k',l') h' D = &n}) =
              sum(0..n) (\s. (if s = 0 then &0 else
                    &(nsum {e | e divides extension_degree (k,k') i * s}
                        (\e. e * CARD {v | curve_place (k,l) h v /\
                                           curve_place_degree (k,l) h v = e})))
                                             *
                  &(CARD {D | D IN group_carrier
                                 (free_abelian_group {w | curve_place (k',l') h'
                                   w}) /\
                              (!w. &0 <= dest_frag D w) /\
                              curve_divisor_degree (k',l') h' D = &(n - s)}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\n. CARD {D | D IN group_carrier
                       (free_abelian_group {w | curve_place (k',l') (h':C->D)
                         w}) /\
                     (!w. &0 <= dest_frag D w) /\
                     curve_divisor_degree (k',l') h' D = &n}`;
      `\s. nsum {e | e divides extension_degree (k,k') (i:A->C) * s}
             (\e. e * CARD {v | curve_place (k,l) (h:A->B) v /\
               curve_place_degree (k,l) h v = e})`;
      `1`] C2_REALIFY)) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[MULT_CLAUSES] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `n:num`]
      CURVE_EFFECTIVE_DIVISORS_COUNT_RECURSION) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `r:num` THEN REWRITE_TAC[IN_NUMSEG] THEN
      STRIP_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k':C ring`; `l':D ring`;
      `i:A->C`;
                   `h':C->D`; `j:B->D`; `r:num`] C2_NN_TOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]]) in
  let vs = fst(strip_exists(rand(snd(strip_forall
             (concl CURVE_CONSTANT_EXTENSION_OF_FINITE))))) in
  let kv' = el 0 vs and lv' = el 1 vs and hv' = el 3 vs in
  let cty = hd(snd(dest_type(type_of kv')))
  and dty = hd(snd(dest_type(type_of lv'))) in
  let d0v = mk_var("D0",hd(snd(dest_type(type_of
    `group_carrier(free_abelian_group
        {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`)))) in
  let btm = `\m. (&(CARD {D | D IN group_carrier
                     (free_abelian_group {w | curve_place (k:A ring,l:B ring)
                       (h:A->B) w}) /\
                   (!w. &0 <= dest_frag D w) /\
                   curve_divisor_degree (k,l) h D = &((d:num) * m)}):real)`
  and atm = inst [cty,`:C`; dty,`:D`]
   `\n. (&(CARD {D | D IN group_carrier
                     (free_abelian_group {w | curve_place (k':C ring,l':D ring)
                       (h':C->D) w}) /\
                   (!w. &0 <= dest_frag D w) /\
                   curve_divisor_degree (k',l') h' D = &n}):real)`
  and mtm = `\s. if s = 0 then (&0:real) else
               &(nsum {e | e divides (d:num) * s}
                  (\e. e * CARD {v | curve_place (k:A ring,l:B ring) (h:A->B) v
                    /\
                                     curve_place_degree (k,l) h v = e}))`
  and rtm = `(&(CARD(ring_carrier(k:A ring))):real) pow d` in
  prove
   (`!k l (h:A->B).
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> ?d. d IN group_carrier(free_abelian_group
                                   {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h d = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP C2_FE_HOM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] C2_LEAST_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN d0v STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:num`]
      CURVE_CONSTANT_EXTENSION_OF_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> itlist X_CHOOSE_THEN vs STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL [el 2 vs; `k:A ring`; kv'] CARD_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; d0v; `d:num`] C2_LOWER)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC))
      THEN
    MP_TAC(ISPECL [kv'; lv'; hv'] C2_UPPER) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `N2:num` ASSUME_TAC)) THEN
    MP_TAC(ISPECL [btm; atm; mtm; `d:num`; `c:real`; rtm; `K:real`;
                   `MAX (N1:num) (N2:num)`] C2_CORE) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_POS];
        REWRITE_TAC[MULT_CLAUSES; REAL_OF_NUM_EQ] THEN
        MATCH_MP_TAC C2_EFF_ZERO_CARD THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_OF_NUM_EQ] THEN
        MATCH_MP_TAC C2_EFF_ZERO_CARD THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC C2_B_SEQ THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL ([`k:A ring`; `l:B ring`; `h:A->B`] @ vs) C2_A_SEQ) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN MATCH_ACCEPT_TAC];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
        ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[RING_0];
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC;
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[MAX] THEN ARITH_TAC];
      DISCH_THEN SUBST_ALL_TAC THEN EXISTS_TAC d0v THEN ASM_REWRITE_TAC[]]);;
