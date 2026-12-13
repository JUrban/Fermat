(* ========================================================================= *)
(* Siegel unit exponents. For a prime q: exponents mu with mu 0 = 0 whose    *)
(* sums against the level-q Bernoulli weights W(v) = 6 v^2 - 6 q v + q^2 at  *)
(* the multiples r x mod q equal e times the indicator of x = 1 or x = q -   *)
(* 1, minus a constant t. For N >= 2: an exponent matrix m with m 0 0 = 0,   *)
(* invariant under (r, s) -> (r, s + r mod N), whose order function ordv x y *)
(* = sum_r sum_s m r s W((r x + s y) mod N) is positive at (1, 0) and        *)
(* strictly smallest there among the primitive vectors (x, y) outside the    *)
(* classes of (+/-1, 0) and y = +/-1.                                        *)
(*                                                                           *)
(* Theorems: SIEGEL_UNIT_EXISTS_EXPONENT_SUM_LEVEL_BERNOULLI_WEIGHT_MUL_EQ_  *)
(* INDICATOR_SUB and SIEGEL_UNIT_EXISTS_PEAKED_EXPONENT.                     *)
(* Proofs: rational                                                          *)
(* combinations of the weights from                                          *)
(* SIEGEL_UNIT_MEM_SPAN_LEVEL_BERNOULLI_WEIGHT_DILATE_IFF_EVEN, a common     *)
(* denominator (gx1), integer shifts (gx4); for the second theorem the       *)
(* target values tt (gy7a) with vanishing totient-weighted sum, so that the  *)
(* constant coefficient is 0 (gy6), the double sum of W over a primitive     *)
(* vector (gy4), the decomposition of ordv (gy8) and the W bounds (gy5,      *)
(* gy5b, gy9).                                                               *)
(* Local helpers: gx1-gx5; gx1, gy1-gy9, gy4a, gy4c, gy5b, gy7a, gy8a, gy8b, *)
(* gy9c. The file needs FLT/mf_siegelunit_bernoulli.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/mf_siegelunit_bernoulli.ml";;

let SIEGEL_UNIT_EXISTS_PEAKED_EXPONENT =
  let gx1 = prove
   (`!(c:num->real) n. (!s. s < n ==> rational(c s))
           ==> ?D. ~(D = 0) /\ !s. s < n ==> integer(&D * c s)`,
    GEN_TAC THEN INDUCT_TAC THENL
    [DISCH_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[LT; ARITH_EQ];
     DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
     ANTS_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `D:num` STRIP_ASSUME_TAC) THEN
     UNDISCH_TAC `!s. s < SUC n ==> rational((c:num->real) s)` THEN
     DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT; RATIONAL_ALT] THEN
     DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC))
       THEN
     EXISTS_TAC `D * k:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
     SUBGOAL_THEN `integer(&k * (c:num->real) n)` ASSUME_TAC THENL
     [REWRITE_TAC[integer; REAL_ABS_MUL; REAL_ABS_NUM] THEN EXISTS_TAC `p:num`
       THEN
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
     X_GEN_TAC `s:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[INTEGER_MUL; INTEGER_CLOSED];
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL;
                  REAL_ARITH `(d * k) * x:real = k * (d * x)`] THEN
      ASM_SIMP_TAC[INTEGER_MUL; INTEGER_CLOSED]]]) in
  let gy1 = prove
   (`!N (h:num->int). ~(N = 0)
         ==> isum(0..N-1) (\r. h((r + 1) MOD N)) = isum(0..N-1) h`,
    REPEAT STRIP_TAC THEN
    MP_TAC(INST [`\u. (h:num->int)(u MOD N)`,`f:num->int`; `0`,`m:num`;
                 `N - 1`,`n:num`] (SPEC_ALL ISUM_DIFFS)) THEN
    ASM_SIMP_TAC[LE_0; MOD_0; ARITH_RULE `~(N = 0) ==> N - 1 + 1 = N`;
                 MOD_REFL; INT_SUB_REFL; ISUM_SUB_NUMSEG] THEN
    SUBGOAL_THEN `isum(0..N-1) (\k. (h:num->int)(k MOD N)) = isum(0..N-1) h`
      SUBST1_TAC THENL
    [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN(ACCEPT_TAC o SYM)]) in
  let gy2 = prove
   (`!N (f:num->int) c. ~(N = 0)
         ==> isum(0..N-1) (\r. f((r + c) MOD N)) = isum(0..N-1) f`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
    [REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
     REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
     MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`N:num`; `\u. (f:num->int)((u + c) MOD N)`] gy1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `i + SUC c = (i + 1) + c`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC CONG_ADD THEN
    REWRITE_TAC[CONG_LMOD; CONG_RMOD; CONG_REFL]) in
  let gy3 = prove
   (`!N. ~(N = 0)
         ==> isum(0..N-1) (\u. &6 * &u pow 2 - &6 * &N * &u + &N pow 2) = &N`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `&0:int`; `&1:int`]
      SIEGEL_UNIT_SUM_LEVEL_BERNOULLI_WEIGHT_ADD_MUL) THEN
    ASM_REWRITE_TAC[GSYM NUM_GCD; GCD_1; INT_ADD_LID; INT_MUL_RID;
                    INT_OF_NUM_REM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[INT_MUL_RID] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `i MOD N = i` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]) in
  let gy4c = prove
   (`!N x y a b i j u.
       (a * x + b * y) MOD N = 1
       ==> (i * x + j * y + u) MOD N =
           ((i + u * a) MOD N * x + (j + u * b) MOD N * y) MOD N`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a * x + b * y == 1) (mod N)` ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[GSYM CONG_LMOD] THEN ASM_REWRITE_TAC[CONG_REFL];
     ALL_TAC] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `(i + u * a) * x + (j + u * b) * y:num` THEN CONJ_TAC THENL
    [UNDISCH_TAC `(a * x + b * y == 1) (mod N)` THEN NUMBER_TAC;
     MATCH_MP_TAC CONG_ADD THEN CONJ_TAC THEN MATCH_MP_TAC CONG_MULT THEN
     REWRITE_TAC[CONG_REFL; CONG_RMOD]]) in
  let gy4a = prove
   (`!(G:num->int) N x y a b u.
       ~(N = 0) /\ (a * x + b * y) MOD N = 1
       ==> isum(0..N-1) (\r. isum(0..N-1) (\s. G((r * x + s * y + u) MOD N))) =
           isum(0..N-1) (\r. isum(0..N-1) (\s. G((r * x + s * y) MOD N)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP gy4c th]) THEN
    TRANS_TAC EQ_TRANS
     `isum(0..N-1) (\r. isum(0..N-1)
        (\s. (G:num->int)(((r + u * a) MOD N * x + s * y) MOD N)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`N:num`;
       `\t. (G:num->int)(((r + u * a) MOD N * x + t * y) MOD N)`; `u * b:num`]
         gy2)
         THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
     MP_TAC(ISPECL [`N:num`;
       `\t. isum(0..N-1) (\s. (G:num->int)((t * x + s * y) MOD N))`; `u *
         a:num`]
       gy2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]) in
  let gy4 = prove
   (`!N x y a b.
       ~(N = 0) /\ (a * x + b * y) MOD N = 1
       ==> isum(0..N-1) (\r. isum(0..N-1) (\s.
             &6 * &((r * x + s * y) MOD N) pow 2 -
             &6 * &N * &((r * x + s * y) MOD N) + &N pow 2)) = &N pow 2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\v. &6 * &v pow 2 - &6 * &N * &v + (&N:int) pow 2`;
                   `N:num`; `x:num`; `y:num`; `a:num`; `b:num`] gy4a) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!c d. isum(0..N-1) (\u. &6 * &((c + d + u) MOD N) pow 2 -
               &6 * &N * &((c + d + u) MOD N) + &N pow 2) = &N`
    ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN
     ONCE_REWRITE_TAC[ARITH_RULE `c + d + u:num = u + (c + d)`] THEN
     MP_TAC(ISPECL [`N:num`; `\v. &6 * &v pow 2 - &6 * &N * &v + (&N:int) pow
       2`;
                    `c + d:num`] gy2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[gy3];
     ALL_TAC] THEN
    MATCH_MP_TAC(INT_RING
     `~((n:int) = &0) /\ n * x = n * n pow 2 ==> x = n pow 2`) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `isum(0..N-1) (\u. isum(0..N-1) (\r. isum(0..N-1) (\s.
        &6 * &((r * x + s * y + u) MOD N) pow 2 -
        &6 * &N * &((r * x + s * y + u) MOD N) + (&N:int) pow 2)))` THEN
    CONJ_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     ASM_SIMP_TAC[ISUM_CONST_NUMSEG; ARITH_RULE `~(N = 0) ==> (N - 1 + 1) - 0 =
       N`];
     ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [ISUM_SWAP_NUMSEG] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ISUM_CONST_NUMSEG; ARITH_RULE `~(N = 0) ==> (N - 1 + 1) - 0 =
      N`] THEN
    CONV_TAC INT_RING) in
  let gy5 = prove
   (`!N v. --(&N pow 2) <= &6 * &v pow 2 - &6 * &N * &v + &N pow 2 /\
           (v <= N ==> &6 * &v pow 2 - &6 * &N * &v + &N pow 2 <= &N pow 2) /\
           ((&6 * &1 pow 2 - &6 * &N * &1 + &N pow 2) -
            (&6 * &v pow 2 - &6 * &N * &v + &N pow 2):int) =
           &6 * (&v - &1) * (&N - &1 - &v)`,
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
    [MP_TAC(SPEC `&2 * &v - &N:int` INT_LE_POW_2) THEN
     MP_TAC(SPEC `&N:int` INT_LE_POW_2) THEN INT_ARITH_TAC;
     DISCH_TAC THEN
     SUBGOAL_THEN `&0 <= &v * (&N - &v:int)` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS; INT_SUB_LE] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LE];
      INT_ARITH_TAC];
     INT_ARITH_TAC]) in
  let gy6 = prove
   (`!N (c:num->real) (tt:num->real).
       2 <= N /\
       sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) * tt r) = &0 /\
       (!r. r < N
            ==> tt r = sum(0..N-1) (\s. c s *
                  (&6 * &((s * r) MOD N) pow 2 - &6 * &N * &((s * r) MOD N) +
                   &N pow 2)))
       ==> c 0 = &0`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "tx"))) THEN
    SUBGOAL_THEN
     `sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) * (tt:num->real) r) =
      sum(0..N-1) (\s. (c:num->real) s *
        sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
          (&6 * &((s * r) MOD N) pow 2 - &6 * &N * &((s * r) MOD N) +
           &N pow 2)))`
    SUBST1_TAC THENL
    [TRANS_TAC EQ_TRANS
      `sum(0..N-1) (\r. sum(0..N-1) (\s. &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
         ((c:num->real) s *
          (&6 * &((s * r) MOD N) pow 2 - &6 * &N * &((s * r) MOD N) +
           &N pow 2))))` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN
      REMOVE_THEN "tx" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(0..N-1) (\s. (c:num->real) s *
        sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
          (&6 * &((s * r) MOD N) pow 2 - &6 * &N * &((s * r) MOD N) +
           &N pow 2))) =
      sum(0..N-1) (\s. if s = 0
                       then c 0 * (&N pow 2 *
                         sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N)))))
                       else &0)`
    SUBST1_TAC THENL
    [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; MOD_0] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`N:num`; `s:num`]
        SIEGEL_UNIT_SUM_TOTIENT_MUL_LEVEL_BERNOULLI_WEIGHT_DILATE_EQ_ZERO) THEN
      ANTS_TAC THENL
      [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
       DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
       DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
       REWRITE_TAC[int_isum; int_mul_th; int_add_th; int_sub_th; int_pow_th;
                   int_of_num_th] THEN
       DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RZERO]]];
     ALL_TAC] THEN
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `&0 < sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))))`
      MP_TAC THENL
    [MATCH_MP_TAC SUM_POS_LT THEN REWRITE_TAC[FINITE_NUMSEG; REAL_POS] THEN
     EXISTS_TAC `1` THEN
     REWRITE_TAC[IN_NUMSEG; GCD_1; PHI_1; REAL_OF_NUM_LT; MULT_CLAUSES;
                 ARITH_RULE `N DIV 1 = N`] THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &N pow 2` MP_TAC THENL
    [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
     ALL_TAC] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC) in
  let gy7a = prove
   (`!N. 2 <= N
         ==> ?tt:num->real.
               (!r. r < N ==> rational(tt r)) /\
               (!r. r < N ==> tt((N - r) MOD N) = tt r) /\
               tt 0 = &N pow 3 + &1 /\
               (!y. 0 < y /\ y < N /\ ~(y = 1 \/ y = N - 1)
                    ==> tt y = &3 * &N pow 3 + &2) /\
               sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) * tt r) =
                 &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `~(sum(0..N-1) (\r. if r = 1 \/ r = N - 1
                         then &((N DIV gcd(r,N)) * phi(gcd(r,N))) else &0) =
                           &0)`
    MP_TAC THENL
    [DISCH_TAC THEN
     MP_TAC(ISPECL [`\r. if r = 1 \/ r = N - 1
                         then &((N DIV gcd(r,N)) * phi(gcd(r,N))) else &0:real`;
                    `0`; `N - 1`] SUM_POS_EQ_0_NUMSEG) THEN
     ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPEC `1`) THEN
     REWRITE_TAC[GCD_1; DIV_1; PHI_1; MULT_CLAUSES; REAL_OF_NUM_EQ] THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
    ABBREV_TAC
     `Spm = sum(0..N-1) (\r. if r = 1 \/ r = N - 1
                         then &((N DIV gcd(r,N)) * phi(gcd(r,N))) else &0)` THEN
    DISCH_TAC THEN
    ABBREV_TAC
     `rest = sum(0..N-1) (\r. if r = 1 \/ r = N - 1 then &0
              else &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
                   (if r = 0 then &N pow 3 + &1 else &3 * &N pow 3 + &2))` THEN
    SUBGOAL_THEN `rational rest /\ rational Spm` STRIP_ASSUME_TAC THENL
    [MAP_EVERY EXPAND_TAC ["rest"; "Spm"] THEN CONJ_TAC THEN
     MATCH_MP_TAC RATIONAL_SUM THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     REPEAT COND_CASES_TAC THEN
     REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD;
       RATIONAL_NUM];
     ALL_TAC] THEN
    EXISTS_TAC `\r. if r = 1 \/ r = N - 1 then --(rest:real) / Spm
                    else if r = 0 then &N pow 3 + &1 else &3 * &N pow 3 + &2`
                      THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [X_GEN_TAC `r:num` THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
     REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD;
       RATIONAL_NUM] THEN
     ASM_SMT_TAC[RATIONAL_CLOSED];
     X_GEN_TAC `r:num` THEN DISCH_TAC THEN ASM_CASES_TAC `r = 0` THENL
     [ASM_SIMP_TAC[SUB_0; MOD_REFL; ARITH_RULE `2 <= N ==> ~(N = 0)`];
      ALL_TAC] THEN
     SUBGOAL_THEN `(N - r) MOD N = N - r` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `(N - r = 1 \/ N - r = N - 1 <=> r = 1 \/ r = N - 1) /\
                   ~(N - r = 0)` (fun th -> ASM_REWRITE_TAC[th]) THEN
     ASM_ARITH_TAC;
     SUBGOAL_THEN `~(0 = 1 \/ 0 = N - 1)` (fun th -> REWRITE_TAC[th]) THEN
     ASM_ARITH_TAC;
     REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `~(y = 0)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(0..N-1) (\r. &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
         (if r = 1 \/ r = N - 1 then --(rest:real) / Spm
          else if r = 0 then &N pow 3 + &1 else &3 * &N pow 3 + &2)) =
      sum(0..N-1) (\r. --(rest:real) / Spm *
         (if r = 1 \/ r = N - 1 then &((N DIV gcd(r,N)) * phi(gcd(r,N))) else
           &0) +
         (if r = 1 \/ r = N - 1 then &0
          else &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
               (if r = 0 then &N pow 3 + &1 else &3 * &N pow 3 + &2)))`
    SUBST1_TAC THENL
    [MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     ASM_CASES_TAC `r = 1 \/ r = N - 1` THEN ASM_REWRITE_TAC[] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
    REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL] THEN REAL_ARITH_TAC) in
  let gy7 = prove
   (`!N. 2 <= N
         ==> ?D (Cz:num->int). ~(D = 0) /\ Cz 0 = &0 /\
               isum(0..N-1) (\s. Cz s *
                 (&6 * &((s * 0) MOD N) pow 2 - &6 * &N * &((s * 0) MOD N) +
                  &N pow 2)) = &D * (&N pow 3 + &1) /\
               !y. 0 < y /\ y < N /\ ~(y = 1 \/ y = N - 1)
                   ==> isum(0..N-1) (\s. Cz s *
                         (&6 * &((s * y) MOD N) pow 2 -
                          &6 * &N * &((s * y) MOD N) + &N pow 2)) =
                       &D * (&3 * &N pow 3 + &2)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `tt:num->real` STRIP_ASSUME_TAC o MATCH_MP gy7a)
      THEN
    MP_TAC(ISPECL [`N:num`; `tt:num->real`]
      SIEGEL_UNIT_MEM_SPAN_LEVEL_BERNOULLI_WEIGHT_DILATE_IFF_EVEN) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cid"))) THEN
    MP_TAC(ISPECL [`N:num`; `c:num->real`; `tt:num->real`] gy6) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`c:num->real`; `N:num`] gx1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!y. y < N
          ==> real_of_int(isum(0..N-1) (\s. int_of_real(&D * (c:num->real) s) *
                (&6 * &((s * y) MOD N) pow 2 - &6 * &N * &((s * y) MOD N) +
                 &N pow 2))) = &D * tt y`
    (LABEL_TAC "ey") THENL
    [X_GEN_TAC `y:num` THEN DISCH_TAC THEN
     REWRITE_TAC[int_isum; int_mul_th; int_add_th; int_sub_th; int_pow_th;
                 int_of_num_th] THEN
     REMOVE_THEN "cid" (MP_TAC o SPEC `y:num`) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN
     SUBGOAL_THEN `real_of_int(int_of_real(&D * (c:num->real) s)) = &D * c s`
       SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`D:num`; `\s. int_of_real(&D * (c:num->real) s)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[];
     ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th] THEN
     SUBGOAL_THEN `real_of_int(int_of_real(&D * (c:num->real) 0)) = &D * c 0`
       SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_MUL_RZERO]];
     ONCE_REWRITE_TAC[int_eq] THEN REMOVE_THEN "ey" (MP_TAC o SPEC `0`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
     ASM_REWRITE_TAC[int_mul_th; int_add_th; int_pow_th; int_of_num_th];
     X_GEN_TAC `y:num` THEN STRIP_TAC THEN ONCE_REWRITE_TAC[int_eq] THEN
     REMOVE_THEN "ey" (MP_TAC o SPEC `y:num`) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN SUBST1_TAC THEN
     ASM_SIMP_TAC[int_mul_th; int_add_th; int_pow_th; int_of_num_th]]) in
  let gy8a = prove
   (`!N (f:num->int) a.
       a < N ==> isum(0..N-1) (\r. if r = a then f r else &0) = f a`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `isum(0..N-1) (\r. if r = a then (f:num->int) a else &0)`
      THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[ISUM_DELTA; IN_NUMSEG; LE_0; ARITH_RULE `a < N ==> a <= N -
       1`]]) in
  let gy8b = prove
   (`!N (f:num->num->int) a.
       a < N
       ==> isum(0..N-1) (\r. isum(0..N-1) (\s. if r = a then f r s else &0)) =
           isum(0..N-1) (\s. f a s)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum(0..N-1) (\r. if r = a then isum(0..N-1) (\s. (f:num->num->int) a s)
                        else &0)` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ISUM_0];
     ASM_SIMP_TAC[ISUM_DELTA; IN_NUMSEG; LE_0; ARITH_RULE `a < N ==> a <= N -
       1`]]) in
  let gy8 = prove
   (`!N K (Cz:num->int) (G:num->int) x y.
       2 <= N /\
       isum(0..N-1) (\r. isum(0..N-1) (\s. G((r * x + s * y) MOD N))) = G 0
       ==> isum(0..N-1) (\r. isum(0..N-1) (\s.
             ((if r = 0 then (if s = 0 then &0 else K) + Cz s else K) -
              (if r = 1 then &1 else &0)) * G((r * x + s * y) MOD N))) =
           isum(0..N-1) (\s. Cz s * G((s * y) MOD N)) -
           isum(0..N-1) (\s. G((x + s * y) MOD N))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!r s. ((if r = 0 then (if s = 0 then &0 else K) + Cz s else K) -
             (if r = 1 then &1 else &0)) * (G:num->int)((r * x + s * y) MOD N) =
            K * G((r * x + s * y) MOD N) -
            (if r = 0 then (if s = 0 then K * G((r * x + s * y) MOD N) else &0)
             else &0) -
            (if r = 1 then G((r * x + s * y) MOD N) else &0) +
            (if r = 0 then (Cz:num->int) s * G((r * x + s * y) MOD N) else &0)`
    (fun th -> REWRITE_TAC[th]) THENL
    [REPEAT GEN_TAC THEN ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[ARITH_EQ]
      THEN
     ASM_CASES_TAC `r = 1` THEN ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[]
       THEN
     INT_ARITH_TAC;
     ALL_TAC] THEN
    REWRITE_TAC[ISUM_ADD_NUMSEG; ISUM_SUB_NUMSEG; ISUM_LMUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 < N /\ 1 < N` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[gy8b] THEN ASM_SIMP_TAC[gy8a] THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT] THEN INT_ARITH_TAC) in
  let gy9c = prove
   (`!N (c:int). ~(N = 0) ==> isum(0..N-1) (\s. c) = &N * c`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ISUM_CONST_NUMSEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC) in
  let gy9 = prove
   (`!N (G:num->int) (f:num->num) lo hi.
       ~(N = 0) /\ (!s. s < N ==> lo <= G(f s) /\ G(f s) <= hi)
       ==> &N * lo <= isum(0..N-1) (\s. G(f s)) /\
           isum(0..N-1) (\s. G(f s)) <= &N * hi`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM gy9c] THEN CONJ_TAC THEN
    (MATCH_MP_TAC ISUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC])) in
  let gy5b = prove
   (`!N v. v < N
           ==> --((&N:int) pow 2) <= &6 * &v pow 2 - &6 * &N * &v + &N pow 2 /\
               &6 * &v pow 2 - &6 * &N * &v + &N pow 2 <= (&N:int) pow 2`,
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`N:num`; `v:num`] gy5) THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN INT_ARITH_TAC) in
  prove
   (`!N. 2 <= N
        ==> ?(m:num->num->num) (ordv:num->num->int).
              (!x y. x < N /\ y < N
                     ==> ordv x y =
                         isum (0..N-1) (\r. isum (0..N-1) (\s.
                           &(m r s) *
                           (&6 * &((r * x + s * y) MOD N) pow 2 -
                            &6 * &N * &((r * x + s * y) MOD N) + &N pow 2)))) /\
              m 0 0 = 0 /\
              (!r s. r < N /\ s < N ==> m r ((s + r) MOD N) = m r s) /\
              &0 < ordv 1 0 /\
              (!x y. x < N /\ y < N /\ (?a b. (a * x + b * y) MOD N = 1) /\
                     ~(y = 0 /\ (x = 1 \/ x = N - 1)) /\ ~(y = 1 \/ y = N - 1)
                     ==> ordv 1 0 < ordv x y)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `D:num` (X_CHOOSE_THEN `Cz:num->int`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "e0") (LABEL_TAC "eyv"))))) o MATCH_MP gy7)
         THEN
    SUBGOAL_THEN `?B. !s. s < N ==> abs((Cz:num->int) s) <= &B`
      (X_CHOOSE_THEN `B:num` (LABEL_TAC "bd")) THENL
    [MP_TAC(ISPECL [`\s. num_of_int(abs((Cz:num->int) s))`; `{s:num | s < N}`]
       UPPER_BOUND_FINITE_SET) THEN
     REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
     DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN EXISTS_TAC `B:num` THEN
     X_GEN_TAC `s:num` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `s:num`) THEN
     ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
     SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
     ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (&D:int) /\ &0 <= (&D - &1) * (&N:int) pow 3`
      (LABEL_TAC "df") THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC INT_LE_MUL THEN CONJ_TAC THENL
      [REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
       MATCH_MP_TAC INT_POW_LE THEN REWRITE_TAC[INT_POS]]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `?mz:num->num->int. !r s.
        mz r s = (if r = 0 then (if s = 0 then &0 else &B + &1) + (Cz:num->int)
          s
                  else &B + &1) - (if r = 1 then &1 else &0)`
    (X_CHOOSE_THEN `mz:num->num->int` (LABEL_TAC "mzd")) THENL
    [EXISTS_TAC `\r s. (if r = 0 then (if s = 0 then &0 else &B + &1) +
                                    (Cz:num->int) s
                        else &B + &1) - (if r = 1 then &1 else &0)` THEN
     REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `!r s. s < N ==> &0 <= (mz:num->num->int) r s`
      (LABEL_TAC "mzp") THENL
    [REPEAT STRIP_TAC THEN USE_THEN "mzd" (fun th -> REWRITE_TAC[th]) THEN
     ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
     [ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "bd" (MP_TAC o C MATCH_MP (ASSUME `s < N:num`) o SPEC `s:num`)
        THEN
      INT_ARITH_TAC;
      COND_CASES_TAC THEN INT_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x < N /\ y < N /\ (?a b. (a * x + b * y) MOD N = 1)
            ==> isum(0..N-1) (\r. isum(0..N-1) (\s.
                  &(num_of_int((mz:num->num->int) r s)) *
                  (&6 * &((r * x + s * y) MOD N) pow 2 - &6 * &N * &((r * x + s
                    * y) MOD N) + &N pow 2))) =
                isum(0..N-1) (\s. (Cz:num->int) s * (&6 * &((s * y) MOD N) pow 2
                  - &6 * &N * &((s * y) MOD N) + &N pow 2)) -
                isum(0..N-1) (\s. (&6 * &((x + s * y) MOD N) pow 2 - &6 * &N *
                  &((x + s * y) MOD N) + &N pow 2))`
    (LABEL_TAC "ov") THENL
    [REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:num` (X_CHOOSE_TAC `b:num`)))) THEN
     TRANS_TAC EQ_TRANS
      `isum(0..N-1) (\r. isum(0..N-1) (\s. (mz:num->num->int) r s *
                           (&6 * &((r * x + s * y) MOD N) pow 2 - &6 * &N * &((r
                             * x + s * y) MOD N) + &N pow 2)))` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      USE_THEN "mzp" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "mzd" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`N:num`; `&B + &1:int`; `Cz:num->int`; `\v. &6 * &v pow 2 -
        &6 * &N * &v + (&N:int) pow 2`;
                     `x:num`; `y:num`] gy8) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`N:num`; `x:num`; `y:num`; `a:num`; `b:num`] gy4) THEN
      ANTS_TAC THENL
      [ASM_SIMP_TAC[ARITH_RULE `2 <= N ==> ~(N = 0)`];
       DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x < N ==> isum(0..N-1) (\s. (&6 * &((x + s * 0) MOD N) pow 2 - &6 * &N
       * &((x + s * 0) MOD N) + &N pow 2)) = &N * (&6 * &x pow 2 - &6 * &N * &x
         + &N pow 2)`
    (LABEL_TAC "sx0") THENL
    [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT] THEN
     MATCH_MP_TAC gy9c THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. &N * --((&N:int) pow 2) <= isum(0..N-1) (\s. (&6 * &((x + s * y) MOD
       N) pow 2 - &6 * &N * &((x + s * y) MOD N) + &N pow 2)) /\
             isum(0..N-1) (\s. (&6 * &((x + s * y) MOD N) pow 2 - &6 * &N * &((x
               + s * y) MOD N) + &N pow 2)) <= &N * (&N:int) pow 2`
    (LABEL_TAC "bxy") THENL
    [REPEAT GEN_TAC THEN
     MP_TAC(ISPECL [`N:num`; `\v. &6 * &v pow 2 - &6 * &N * &v + (&N:int) pow
       2`; `\s. (x + s * y) MOD N`;
                    `--((&N:int) pow 2)`; `(&N:int) pow 2`] gy9) THEN
     REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     X_GEN_TAC `s:num` THEN DISCH_TAC THEN MATCH_MP_TAC gy5b THEN
     ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `2 <= N ==> ~(N = 0)`];
     ALL_TAC] THEN
    EXISTS_TAC `\r s. num_of_int((mz:num->num->int) r s)` THEN
    EXISTS_TAC
     `\x y. isum(0..N-1) (\r. isum(0..N-1) (\s.
            &(num_of_int((mz:num->num->int) r s)) * (&6 * &((r * x + s * y) MOD
              N) pow 2 - &6 * &N * &((r * x + s * y) MOD N) + &N pow 2)))` THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN REFL_TAC;
     USE_THEN "mzd" (fun th -> REWRITE_TAC[th]) THEN
     ASM_REWRITE_TAC[ARITH_EQ; INT_ADD_LID; INT_SUB_RZERO; NUM_OF_INT_OF_NUM];
     REPEAT STRIP_TAC THEN AP_TERM_TAC THEN USE_THEN "mzd" (fun th ->
       REWRITE_TAC[th]) THEN
     ASM_CASES_TAC `r = 0` THEN ASM_SIMP_TAC[ADD_CLAUSES; MOD_LT];
     USE_THEN "ov" (MP_TAC o SPECL [`1`; `0`]) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `2 <= N ==> 1 < N /\ 0 < N`] THEN
      MAP_EVERY EXISTS_TAC [`1`; `0`] THEN
      ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT; ARITH_RULE `2 <= N ==> 1 <
        N`];
      DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
     USE_THEN "bxy" (MP_TAC o SPECL [`1`; `0`]) THEN USE_THEN "df" MP_TAC THEN
     INT_ARITH_TAC;
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     USE_THEN "ov" (MP_TAC o SPECL [`1`; `0`]) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `2 <= N ==> 1 < N /\ 0 < N`] THEN
      MAP_EVERY EXISTS_TAC [`1`; `0`] THEN
      ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT; ARITH_RULE `2 <= N ==> 1 <
        N`];
      DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "ov" (MP_TAC o SPECL [`x:num`; `y:num`]) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
     ASM_CASES_TAC `y = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `~(x = 0)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN
       UNDISCH_TAC `(a * 0 + b * 0) MOD N = 1` THEN
       REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ASM_SIMP_TAC[MOD_LT;
         ARITH_EQ];
       ALL_TAC] THEN
      SUBGOAL_THEN `2 <= x /\ x + 2 <= N` ASSUME_TAC THENL
      [MAP_EVERY UNDISCH_TAC
        [`~(x = 0)`; `x < N:num`; `~(0 = 0 /\ (x = 1 \/ x = N - 1))`] THEN
       ARITH_TAC;
       ALL_TAC] THEN
      SUBGOAL_THEN `&2 <= (&x:int) /\ (&x:int) + &2 <= &N` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < &N * (&6 * (&x - &1) * (&N - &1 - &x):int)` ASSUME_TAC
      THENL
      [REPEAT(MATCH_MP_TAC INT_LT_MUL THEN CONJ_TAC) THEN
       UNDISCH_TAC `&2 <= (&x:int) /\ (&x:int) + &2 <= &N` THEN INT_ARITH_TAC;
       ALL_TAC] THEN
      SUBGOAL_THEN `1 < N` ASSUME_TAC THENL
      [UNDISCH_TAC `2 <= N` THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "sx0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `1 < N`);
                                           MATCH_MP th (ASSUME `x < N:num`)])
                                             THEN
      UNDISCH_TAC `&0 < &N * (&6 * (&x - &1) * (&N - &1 - &x):int)` THEN
      INT_ARITH_TAC;
      SUBGOAL_THEN `0 < y /\ y < N /\ ~(y = 1 \/ y = N - 1)` ASSUME_TAC THENL
      [MAP_EVERY UNDISCH_TAC [`~(y = 0)`; `y < N:num`; `~(y = 1 \/ y = N - 1)`]
        THEN
       ARITH_TAC;
       ALL_TAC] THEN
      USE_THEN "eyv" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `0 < y /\ y < N /\ ~(y = 1 \/ y = N - 1)`)]) THEN
      USE_THEN "bxy" (MP_TAC o SPECL [`x:num`; `y:num`]) THEN
      USE_THEN "bxy" (MP_TAC o SPECL [`1`; `0`]) THEN USE_THEN "df" MP_TAC THEN
      INT_ARITH_TAC]]);;
