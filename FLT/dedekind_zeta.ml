(* ========================================================================= *)
(* The Dedekind zeta function of a number field for real s > 1, and the      *)
(* primes of degree one: log zeta_K(s) = -log(s - 1) + O(1) as s -> 1+, and  *)
(* the same for sum_p #{q | N q = p} p^-s over the rational primes p. This   *)
(* is the analytic half of the Frobenius density theorem;                    *)
(* FLT/frobdensity.ml has the Galois half.                                   *)
(*                                                                           *)
(* No new constants: zeta_K(s) is the Dirichlet series                       *)
(*   real_infsum (from 1)                                                    *)
(*    (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\                  *)
(*                     ~(j = {ring_0 k}) /\                                  *)
(*                     ideal_norm (ring_of_integers k) j = m}) *             *)
(*         inv(&m rpow s))                                                   *)
(* and the degree-one count is CARD {q | prime_ideal (ring_of_integers k) q  *)
(* /\ ring_of_num k p IN q /\ ideal_norm (ring_of_integers k) q = p}.        *)
(*                                                                           *)
(* The route needs no integrals and no regulator:                            *)
(*  - c N <= #{j | N j <= N} <= C N. The box principle on an integral basis  *)
(*    gives the upper bound; the elements m + sum_i c_i w_i with small c_i,  *)
(*    and Northcott for the quotients, give the lower bound.                 *)
(*  - Abel summation and 1/(s-1) <= zeta(s) <= s/(s-1) then give             *)
(*    c/(s-1) <= zeta_K(s) <= C/(s-1) near s = 1.                            *)
(*  - The Euler product in both directions: the squarefree products of a     *)
(*    finite set of primes are distinct ideals, and every ideal of norm      *)
(*    <= N factors into primes of norm <= N. So the sum of N P^-s over the   *)
(*    nonzero primes is -log(s - 1) + O(1) (NUMBER_FIELD_PRIME_IDEALS_LOG).  *)
(*  - The primes of non-prime norm p^f, f >= 2, contribute at most 2 [K:Q].  *)
(*                                                                           *)
(* The ideal-count bounds (NUMBER_FIELD_IDEAL_COUNT_UPPER and _LOWER) and    *)
(* the zeta bounds (NUMBER_FIELD_ZETA_BOUNDS) are also the starting point    *)
(* for the asymptotic #{a | N a <= x} = c_K x + O(x^(1-1/n)), or the residue *)
(* of zeta_K at s = 1, which need the regulator and the volume of a          *)
(* fundamental domain on top of these bounds.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

needs "ANT/classgroup.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/prime_split.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/dedekind_zeta.ml";;

(* ------------------------------------------------------------------------- *)
(* Real series, finite products and logarithms.                              *)
(* ------------------------------------------------------------------------- *)

(* The real zeta function: 1/(s-1) <= zeta(s) <= s/(s-1) for s > 1.          *)
let ZETA_REAL_BOUNDS = prove
 (`!s. &1 < s
       ==> real_summable (from 1) (\m. inv(&m rpow s)) /\
           inv(s - &1) <= real_infsum (from 1) (\m. inv(&m rpow s)) /\
           real_infsum (from 1) (\m. inv(&m rpow s)) <= s / (s - &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`1`; `s:real`] REAL_SUMMABLE_ZETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
  REWRITE_TAC[REAL_SERIES_FROM] THEN
  ABBREV_TAC `Zt = real_infsum (from 1) (\m. inv(&m rpow s))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> sum(1..n) (\m. inv(&m rpow s)) <=
            &1 + (&1 - &n rpow (&1 - s)) / (s - &1)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[SUM_SING_NUMSEG; ARITH] THEN
      REWRITE_TAC[RPOW_ONE; REAL_INV_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`;
                 ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
    MP_TAC(SPECL [`&n:real`; `s:real`] RPOW_TELESCOPE_BOUNDS) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (&1 - (&n + &1) rpow (&1 - s)) / (s - &1) <=
        sum(1..n) (\m. inv(&m rpow s))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; REAL_ADD_LID; RPOW_ONE] THEN
      REWRITE_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    MP_TAC(SPECL [`&n + &1:real`; `s:real`] RPOW_TELESCOPE_BOUNDS) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
    REWRITE_TAC[REAL_ARITH `(n + &1) + &1 = n + &2:real`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
    EXISTS_TAC `\n. (&1 - (&n + &1) rpow (&1 - s)) / (s - &1)` THEN
    EXISTS_TAC `\n. sum(1..n) (\m. inv(&m rpow s))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `inv x = (&1 - &0) * inv x`] THEN
    MATCH_MP_TAC REALLIM_RMUL THEN MATCH_MP_TAC REALLIM_SUB THEN
    REWRITE_TAC[REALLIM_CONST] THEN
    MP_TAC(ISPECL [`sequentially`; `\n. inv(&n + &1)`; `&0:real`; `s - &1:real`]
      REALLIM_RPOW) THEN
    REWRITE_TAC[REALLIM_1_OVER_N_OFFSET; RPOW_ZERO] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 < s:real ==> ~(s - &1 = &0)`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[RPOW_INV; GSYM RPOW_NEG] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\n. sum(1..n) (\m. inv(&m rpow s))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z:real`) THEN
    SUBGOAL_THEN `s / (s - &1) = &1 + &1 / (s - &1)` SUBST1_TAC THENL
     [UNDISCH_TAC `&1 < s:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x / d ==> &1 + (&1 - x) / d <= &1 + &1 / d`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; REAL_ARITH
                 `&1 < s:real ==> &0 <= s - &1`]]);;

let SUM_ABEL_NUMSEG = prove
 (`!(a:num->real) (f:num->real) M.
        1 <= M
        ==> sum(1..M) (\m. a m * f m) =
            f(M + 1) * sum(1..M) a +
            sum(1..M) (\k. sum(1..k) a * (f k - f(k + 1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `\k. sum(1..k) (a:num->real)`; `1`; `M:num`]
    SUM_PARTIAL_PRE) THEN
  ASM_REWRITE_TAC[SUB_REFL] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x:real = x' /\ y:real = --y' ==> x = z - y ==> x' = z + y'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SUM_CLAUSES_RIGHT; ARITH_RULE `1 <= k ==> 0 < k`] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let REAL_MUL_LE_ABS_MUL = prove
 (`!C x Z. &0 <= x /\ x <= Z ==> C * x <= abs C * (Z:real)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * x:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(C * x:real)` THEN
    REWRITE_TAC[REAL_ABS_LE; REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs x = x:real` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_LE_REFL]];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* A Dirichlet series with nonnegative coefficients whose partial sums lie   *)
(* between c N (for N >= N0) and C N is summable for s > 1, and lies between *)
(* c zeta(s) - c N0 and C zeta(s).                                           *)
let DIRICHLET_SERIES_LINEAR_COUNT = prove
 (`!(a:num->real) C c N0 s.
        (!m. &0 <= a m) /\ &0 <= c /\
        (!N. sum(1..N) a <= C * &N) /\
        (!N. N0 <= N ==> c * &N <= sum(1..N) a) /\
        &1 < s
        ==> real_summable (from 1) (\m. a m * inv(&m rpow s)) /\
            c * real_infsum (from 1) (\m. inv(&m rpow s)) - c * &N0 <=
            real_infsum (from 1) (\m. a m * inv(&m rpow s)) /\
            real_infsum (from 1) (\m. a m * inv(&m rpow s)) <=
            C * real_infsum (from 1) (\m. inv(&m rpow s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `s:real` ZETA_REAL_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Zt = real_infsum (from 1) (\m. inv(&m rpow s))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `f = \m. inv(&m rpow s)` THEN
  SUBGOAL_THEN
   `(!m. &0 <= (f:num->real) m) /\ (!m. 1 <= m ==> f(m + 1) <= f m) /\
    (!m. 1 <= m ==> f m <= &1) /\ f 1 = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS; RPOW_ONE; REAL_INV_1] THEN
    CONJ_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN
        REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN
        REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
        CONJ_TAC THENL [ARITH_TAC; ASM_REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_INV_LE_1 THEN
      MATCH_MP_TAC(REAL_ARITH
                   `&1 rpow s = &1 /\ &1 rpow s <= x ==> &1 <= x`) THEN
      CONJ_TAC THENL [REWRITE_TAC[RPOW_ONE]; MATCH_MP_TAC RPOW_LE2] THEN
      REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\m. (a:num->real) m * inv(&m rpow s)) = (\m. a m * f m)`
  SUBST1_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. 1 <= M
        ==> sum(1..M) (f:num->real) =
            f(M + 1) * &M + sum(1..M) (\k. &k * (f k - f(k + 1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\m:num. &1:real`; `f:num->real`; `M:num`]
           SUM_ABEL_NUMSEG) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID; SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID] THEN
    REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. sum(1..M) (\m. (a:num->real) m * f m) <= C * sum(1..M) f`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:num` THEN ASM_CASES_TAC `M = 0` THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_RZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:num->real`; `f:num->real`; `M:num`] SUM_ABEL_NUMSEG) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(M = 0) ==> 1 <= M`] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(M = 0) ==> 1 <= M`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `C * x * y:real = x * C * y`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_SUB_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. 1 <= M /\ N0 <= M
        ==> c * sum(1..M) f - c * &N0 <= sum(1..M) (\m. (a:num->real) m * f m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:num->real`; `f:num->real`; `M:num`] SUM_ABEL_NUMSEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_eq(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= x' /\ y <= y' + e ==> (x + y) - e <= x' + y':real`) THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `c * x * y:real = x * c * y`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..M) (\k. sum(1..k) a * (f k - f(k + 1)) +
                              c * &N0 * (f k - (f:num->real)(k + 1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= (f:num->real) k - f(k + 1)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_SUB_LE]; ALL_TAC] THEN
      ASM_CASES_TAC `N0 <= k:num` THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= z ==> x <= y + z:real`) THEN
        CONJ_TAC THENL
         [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[];
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]];
        MATCH_MP_TAC(REAL_ARITH `x <= z /\ &0 <= y ==> x <= y + z:real`) THEN
        CONJ_TAC THENL
         [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
          UNDISCH_TAC `~(N0 <= k:num)` THEN ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[SUM_ADD_NUMSEG] THEN
      MATCH_MP_TAC(REAL_ARITH `y <= e ==> x + y <= x + e:real`) THEN
      REWRITE_TAC[SUM_LMUL] THEN
      ASM_SIMP_TAC[SUM_DIFFS] THEN
      REWRITE_TAC[REAL_ARITH
                  `c * n * (&1 - f) <= c * n <=> &0 <= c * n * f:real`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM] o check
    (fun th -> concl th = `real_summable (from 1) (f:num->real)`)) THEN
  ASM_REWRITE_TAC[REAL_SERIES_FROM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!M. sum(1..M) (f:num->real) <= Zt` ASSUME_TAC THENL
   [X_GEN_TAC `M:num` THEN
    MP_TAC(ISPECL [`f:num->real`; `from 1`; `M:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    ASM_REWRITE_TAC[FROM_INTER_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\M. sum(1..M) (\m. (a:num->real) m * f m)`
    CONVERGENT_REAL_BOUNDED_MONOTONE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `abs C * Zt + &1:real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= x:real ==> &0 < x + &1`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(s - &1)` THEN
        ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `M:num` THEN
      SUBGOAL_THEN `&0 <= sum(1..M) (\m. (a:num->real) m * f m) /\
                    &0 <= sum(1..M) (f:num->real)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
        ASM_SIMP_TAC[REAL_LE_MUL];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
        free_in `C:real` (concl th) && is_forall(concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
        free_in `Zt:real` (concl th) && is_forall(concl th))) THEN
      MP_TAC(SPECL [`C:real`; `sum(1..M) (f:num->real)`; `Zt:real`]
        REAL_MUL_LE_ABS_MUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISJ1_TAC THEN X_GEN_TAC `M:num` THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC M`] THEN
      ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_MUL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:real`) THEN
  SUBGOAL_THEN `((\m. (a:num->real) m * f m) real_sums l) (from 1)` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[REAL_SERIES_FROM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_summable]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
    EXISTS_TAC `\M. c * sum(1..M) (f:num->real) - c * &N0` THEN
    EXISTS_TAC `\M. sum(1..M) (\m. (a:num->real) m * f m)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
      MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `N0 + 1` THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
    EXISTS_TAC `\M. sum(1..M) (\m. (a:num->real) m * f m)` THEN
    EXISTS_TAC `\M. C * sum(1..M) (f:num->real)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE] THEN
    MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC[]]);;

let SUM_CROSS_MUL = prove
 (`!s t (f:A->real) (g:B->real).
        FINITE s /\ FINITE t
        ==> sum (s CROSS t) (\z. f(FST z) * g(SND z)) = sum s f * sum t g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_PRODUCT o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CROSS] THEN MATCH_MP_TAC SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]);;

let PRODUCT_ONE_ADD_EXPAND = prove
 (`!s (x:A->real).
        FINITE s
        ==> product s (\i. &1 + x i) = sum {u | u SUBSET s} (\u. product u x)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; POWERSET_CLAUSES; SUM_SING] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `x:A->real` THEN
  SUBGOAL_THEN `FINITE {u:A->bool | u SUBSET t}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(u:A->bool) /\ ~((a:A) IN u)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBSET]; ASM_SIMP_TAC[PRODUCT_CLAUSES]]);;

let PRODUCT_SUM_POW_EXPAND = prove
 (`!s (x:A->real) E.
        FINITE s
        ==> product s (\i. sum (0..E) (\j. x i pow j)) =
            sum {e | (!i. i IN s ==> e i <= E) /\ (!i. ~(i IN s) ==> e i = 0)}
                (\e. product s (\i. x i pow (e i)))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[PRODUCT_CLAUSES; NOT_IN_EMPTY] THEN
    SUBGOAL_THEN `{e:A->num | !i. e i = 0} = {\i. 0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_SING] THEN REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_SING; PRODUCT_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A->real`; `E:num`] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
  ABBREV_TAC
   `Ft = {e | (!i. i IN t ==> e i <= E) /\ (!i:A. ~(i IN t) ==> e i = 0)}` THEN
  SUBGOAL_THEN `FINITE(Ft:(A->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ft" THEN
    MP_TAC(ISPECL [`0`; `E + 1`; `0..E`; `CARD(t:A->bool)`; `t:A->bool`]
      HAS_SIZE_FUNSPACE) THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_NUMSEG; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{e | (!i. i IN a INSERT t ==> e i <= E) /\
         (!i:A. ~(i IN a INSERT t) ==> e i = 0)} =
    IMAGE (\(j,e) i. if i = a then j else e i) ((0..E) CROSS Ft)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Ft" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                IN_NUMSEG; LE_0; IN_INSERT] THEN
    X_GEN_TAC `e:A->num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
        [`(e:A->num) a`; `\i. if i = a then 0 else (e:A->num) i`] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `f:A->num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`j1:num`; `f1:A->num`; `j2:num`; `f2:A->num`] THEN
    EXPAND_TAC "Ft" THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ; FUN_EQ_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN REWRITE_TAC[];
      X_GEN_TAC `i:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN
      ASM_CASES_TAC `i:A = a` THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum ((0..E) CROSS Ft)
        (\z. (x:A->real) a pow (FST z) * product t
         (\i. x i pow (SND z i)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_CROSS_MUL; FINITE_NUMSEG] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_DEF] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `f:A->num`] THEN
    EXPAND_TAC "Ft" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

let REAL_LE_LOG_1_ADD_POW2 = prove
 (`!x. &0 <= x ==> x <= log(&1 + x) + x pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--x / (&1 + x)` LOG_LE_STRONG) THEN
  SUBGOAL_THEN `&1 + --x / (&1 + x) = inv(&1 + x)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= x:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 <= x:real ==> &0 < &1 + x`] THEN
  ASM_SIMP_TAC[LOG_INV; REAL_ARITH `&0 <= x:real ==> &0 < &1 + x`] THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN REWRITE_TAC[GSYM real_div] THEN
  MATCH_MP_TAC(REAL_ARITH `x - y <= z ==> --l <= --y ==> x <= l + z:real`) THEN
  SUBGOAL_THEN `x - x / (&1 + x) = x pow 2 / (&1 + x)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= x:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= x:real ==> &0 < &1 + x`] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x * y ==> y <= y * (&1 + x:real)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE]);;

let REAL_SUM_GP_LE_EXP = prove
 (`!x E. &0 <= x /\ x <= inv(&2)
         ==> sum(0..E) (\e. x pow e) <= exp(x + &2 * x pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&1 + (x + &2 * x pow 2):real` THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&1 - x:real` THEN
  REWRITE_TAC[SUM_GP_BASIC] THEN
  MP_TAC(SPECL [`x:real`; `SUC E`] REAL_POW_LE) THEN
  SUBGOAL_THEN `&0 <= x pow 2 * (&1 - &2 * x:real)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Counting the ideals of bounded norm.                                      *)
(* ------------------------------------------------------------------------- *)

(* Each nonzero ideal j contains a nonzero element with integral-basis       *)
(* coordinates at most N(j)^(1/n) (the box principle), and (a) = j j' with   *)
(* N(j') bounded independently of j.                                         *)

(* The elements m + sum_i c_i w_i with |c_i| <= m DIV 2Bn have all           *)
(* conjugates within m/2 of m; two of them generating the same ideal differ  *)
(* by a factor with all conjugates at most 3, and there are finitely many of *)
(* those (Northcott).                                                        *)

let NUMBER_FIELD_IDEAL_WEIGHTED_COUNT_SUM = prove
 (`!k:A ring (f:num->real) M.
        number_field k
        ==> sum(1..M) (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                      ~(j = {ring_0 k}) /\
                                      ideal_norm (ring_of_integers k) j = m}) *
                           f m) =
            sum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) j <= M}
                (\j. f(ideal_norm (ring_of_integers k) j))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `SM = {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
              ideal_norm (ring_of_integers k) (j:A->bool) <= M}` THEN
  SUBGOAL_THEN `FINITE(SM:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "SM" THEN ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\j. ideal_norm (ring_of_integers k) (j:A->bool)`;
                 `\j. (f:num->real)(ideal_norm (ring_of_integers k)
                                      (j:A->bool))`;
                 `SM:(A->bool)->bool`; `1..M`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    EXPAND_TAC "SM" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `j:A->bool`]
      RING_OF_INTEGERS_FINITE_QUOTIENT) THEN
    ASM_REWRITE_TAC[ideal_norm] THEN
    SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{j | j IN SM /\ ideal_norm (ring_of_integers k) (j:A->bool) = m} =
    {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
         ideal_norm (ring_of_integers k) j = m}`
  SUBST1_TAC THENL
   [EXPAND_TAC "SM" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) = m}
        (\j. (f:num->real) m)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_CONST o rand o snd) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL];
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The Dedekind zeta function near s = 1.                                    *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ZETA_BOUNDS = prove
 (`!k:A ring.
        number_field k
        ==> ?d c C. &0 < d /\ &0 < c /\
                    !s. &1 < s /\ s < &1 + d
                        ==> real_summable (from 1)
                             (\m. &(CARD {j | ring_ideal
                                          (ring_of_integers k) j /\
                                              ~(j = {ring_0 k}) /\
                                              ideal_norm (ring_of_integers k) j
                                              = m}) * inv(&m rpow s)) /\
                            c / (s - &1) <=
                            real_infsum (from 1)
                             (\m. &(CARD {j | ring_ideal
                                          (ring_of_integers k) j /\
                                              ~(j = {ring_0 k}) /\
                                              ideal_norm (ring_of_integers k) j
                                              = m}) * inv(&m rpow s)) /\
                            real_infsum (from 1)
                             (\m. &(CARD {j | ring_ideal
                                          (ring_of_integers k) j /\
                                              ~(j = {ring_0 k}) /\
                                              ideal_norm (ring_of_integers k) j
                                              = m}) * inv(&m rpow s)) <=
                            C / (s - &1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `a = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                    ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) =
                          m}):real` THEN
  SUBGOAL_THEN
   `!N. sum(1..N) (a:num->real) =
        &(CARD {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) <= N})`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "a" THEN
    MATCH_MP_TAC NUMBER_FIELD_IDEAL_COUNT_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_IDEAL_COUNT_UPPER) THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_IDEAL_COUNT_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num` (X_CHOOSE_TAC `N0:num`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:num`) THEN
  SUBGOAL_THEN `~(c0:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `N0 + 1` o check (fun th ->
      free_in `c0:num` (concl th))) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`inv(&2 * &N0 + &2)`; `inv(&c0) / &2`; `&2 * &C0:real`] THEN
  REWRITE_TAC[REAL_LT_INV_EQ] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_NZ] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `s < &2:real` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1 + inv(&2 * &N0 + &2)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 + x <= &2:real`) THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->real`; `&C0:real`; `inv(&c0):real`; `N0:num`;
                 `s:real`] DIRICHLET_SERIES_LINEAR_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_OF_NUM_MUL;
                    REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `inv c * n <= m <=> n * inv c <= m`] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `s:real` ZETA_REAL_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "a" THEN
  ABBREV_TAC `Zt = real_infsum (from 1) (\m. inv(&m rpow s))` THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
  [
  SUBGOAL_THEN `&2 * &N0 + &2 < inv(s - &1)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `x <= y ==> z <= x ==> z <= y:real`) o check (fun th ->
    free_in `N0:num` (concl th) && is_binary "real_le" (concl th))) THEN
  REWRITE_TAC[real_div; GSYM REAL_SUB_LDISTRIB; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_REAL_ARITH_TAC;
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `x <= y ==> y <= z ==> x <= z:real`) o check (fun th ->
    free_in `C0:num` (concl th) && is_binary "real_le" (concl th))) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&C0 * (s / (s - &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `&2 * c = c * &2:real`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_REAL_ARITH_TAC]]);;

let NUMBER_FIELD_IDEAL_SUM_LE_ZETA = prove
 (`!k:A ring S s.
        number_field k /\ FINITE S /\
        (!j. j IN S ==> ring_ideal (ring_of_integers k) j /\
         ~(j = {ring_0 k})) /\
        &1 < s
        ==> real_summable (from 1)
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                              ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) j = m}) *
                  inv(&m rpow s)) /\
            sum S (\j. inv(&(ideal_norm (ring_of_integers k) j) rpow s)) <=
            real_infsum (from 1)
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                              ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) j = m}) *
                  inv(&m rpow s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `a = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                    ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) =
                          m}):real` THEN
  SUBGOAL_THEN
   `(\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) (j:A->bool) = m}) *
         inv(&m rpow s)) = (\m. a m * inv(&m rpow s))`
  SUBST1_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_IDEAL_COUNT_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C0:num`) THEN
  MP_TAC(ISPECL [`a:num->real`; `&C0:real`; `&0:real`; `0`; `s:real`]
    DIRICHLET_SERIES_LINEAR_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL; REAL_MUL_LZERO] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[REAL_POS] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_COUNT_SUM; REAL_OF_NUM_MUL; REAL_OF_NUM_LE;
                 SUM_POS_LE_NUMSEG; REAL_POS];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\j. ideal_norm (ring_of_integers k) (j:A->bool)`;
                 `S:(A->bool)->bool`]
    UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..M) (\m. (a:num->real) m * inv(&m rpow s))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `\m. inv(&m rpow s)`; `M:num`]
      NUMBER_FIELD_IDEAL_WEIGHTED_COUNT_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
    MP_TAC(ISPECL [`\m. (a:num->real) m * inv(&m rpow s)`; `from 1`; `M:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    ASM_REWRITE_TAC[FROM_INTER_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    EXPAND_TAC "a" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]]);;


(* ------------------------------------------------------------------------- *)
(* Comparison with the sum over the prime ideals.                            *)
(* ------------------------------------------------------------------------- *)

(* The squarefree products of a finite set of nonzero primes are distinct    *)
(* ideals, so prod (1 + N P^-s) <= zeta_K(s); with x <= log(1 + x) + x^2     *)
(* this bounds the prime sum by log zeta_K(s) + zeta_K(2).                   *)
let NUMBER_FIELD_PRIME_IDEAL_SUM_LE_LOG_ZETA = prove
 (`!k:A ring Tp s.
        number_field k /\ FINITE Tp /\
        (!P. P IN Tp ==> prime_ideal (ring_of_integers k) P /\
         ~(P = {ring_0 k})) /\
        &1 < s
        ==> sum Tp (\P. inv(&(ideal_norm (ring_of_integers k) P) rpow s)) <=
            log(real_infsum (from 1)
                 (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m}) *
                      inv(&m rpow s))) +
            real_infsum (from 1)
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                              ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) j = m}) *
                  inv(&m rpow &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ABBREV_TAC
   `Zt = \t. real_infsum (from 1)
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                          ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k)
                                (j:A->bool) = m}) *
                  inv(&m rpow t))` THEN
  SUBGOAL_THEN
   `!S t. FINITE S /\
          (!j. j IN S ==> ring_ideal (ring_of_integers k) j /\
           ~(j = {ring_0 k})) /\
          &1 < t
          ==> sum S (\j. inv(&(ideal_norm (ring_of_integers k) (j:A->bool))
                               rpow t)) <= Zt t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Zt" THEN
    MP_TAC(SPECL [`k:A ring`; `S:(A->bool)->bool`; `t:real`]
      NUMBER_FIELD_IDEAL_SUM_LE_ZETA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN Tp
        ==> &2 <= (&(ideal_norm (ring_of_integers k) (P:A->bool)):real) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. real_infsum (from 1)
         (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                          ideal_norm (ring_of_integers k) (j:A->bool) = m}) *
              inv(&m rpow t)) = (Zt:real->real) t`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "Zt" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `x = \P. inv(&(ideal_norm (ring_of_integers k) (P:A->bool))
                          rpow s)` THEN
  SUBGOAL_THEN
   `!P:A->bool. P IN Tp ==> &0 <= x P /\
                            x P pow 2 <=
                            inv(&(ideal_norm (ring_of_integers k) P) rpow &2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) && free_in `&2:real` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`&(ideal_norm (ring_of_integers k) (P:A->bool)):real`,
             `y:real`) THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2; GSYM REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&2 <= y:real ==> &0 < y`] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&2 <= y:real ==> &0 < y`] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U:(A->bool)->bool.
      U SUBSET Tp
      ==> ring_ideal (ring_of_integers k)
            (ideal_product (ring_of_integers k) U (\P. P)) /\
          ~(ideal_product (ring_of_integers k) U (\P. P) = {ring_0 k}) /\
          inv(&(ideal_norm (ring_of_integers k)
                 (ideal_product (ring_of_integers k) U (\P. P))) rpow s) =
          product U x /\
          (!Q. Q IN U <=>
               prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
               ideal_product (ring_of_integers k) U (\P. P) SUBSET Q)`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `U:(A->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(U:(A->bool)->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `U:(A->bool)->bool`;
                     `\P:A->bool. P`] IDEAL_PRODUCT_EQ_ZERO) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; NUMBER_FIELD_IMP_FIELD;
                   RING_OF_INTEGERS] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[SUBSET; PRIME_IMP_RING_IDEAL];
        DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[SUBSET]];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `U:(A->bool)->bool`;
                     `\P:A->bool. P`] IDEAL_NORM_IDEAL_PRODUCT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        ASM_SMT_TAC[SUBSET; PRIME_IMP_RING_IDEAL];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; RPOW_PRODUCT; PRODUCT_INV] THEN
      ASM_SIMP_TAC[GSYM PRODUCT_INV] THEN EXPAND_TAC "x" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `U:(A->bool)->bool`;
                   `\P:A->bool. 1`]
                     DEDEKIND_IDEAL_PRODUCT_PRIME_POW_UNIQUE) THEN
    REWRITE_TAC[ARITH_RULE `~(1 = 0)`] THEN
    SUBGOAL_THEN
     `ideal_product (ring_of_integers k) U
        (\P:A->bool. ideal_pow (ring_of_integers k) P 1) =
      ideal_product (ring_of_integers k) U (\P. P)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN
      ASM_SMT_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product Tp (\P:A->bool. &1 + (x:(A->bool)->real) P) <= (Zt:real->real) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_ONE_ADD_EXPAND] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (IMAGE (\U. ideal_product (ring_of_integers k) U (\P:A->bool. P))
                 {U | U SUBSET Tp})
          (\j. inv(&(ideal_norm (ring_of_integers k) j) rpow s))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`U1:(A->bool)->bool`; `U2:(A->bool)->bool`] THEN
        STRIP_TAC THEN
        REMOVE_THEN "fac" (fun th ->
          MP_TAC(SPEC `U1:(A->bool)->bool` th) THEN
          MP_TAC(SPEC `U2:(A->bool)->bool` th)) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[EXTENSION];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
        REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `U:(A->bool)->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "fac" (MP_TAC o SPEC `U:(A->bool)->bool`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `Zt:real->real` (concl th) &&
        is_imp(snd(strip_forall(concl th))))) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_POWERSET; FORALL_IN_IMAGE;
                   IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum Tp (\P:A->bool. log(&1 + (x:(A->bool)->real) P)) +
              sum Tp (\P. x P pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[REAL_LE_LOG_1_ADD_POW2];
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\P:A->bool. &1 + (x:(A->bool)->real) P`;
                     `Tp:(A->bool)->bool`] LOG_PRODUCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ARITH `&0 <= x:real ==> &0 < &1 + x`];
        DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PRODUCT_POS_LT THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x:real ==> &0 < &1 + x`];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum Tp (\P. inv(&(ideal_norm (ring_of_integers k)
                                   (P:A->bool)) rpow &2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `Zt:real->real` (concl th) &&
          is_imp(snd(strip_forall(concl th))))) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV]]]);;

(* Unique factorization: a sum over ideals whose prime factors lie in T,     *)
(* with exponents at most E, is at most the truncated Euler product over T.  *)
let NUMBER_FIELD_IDEAL_SUM_LE_EULER_PRODUCT = prove
 (`!k:A ring Tm S E s.
        number_field k /\ FINITE Tm /\ FINITE S /\
        (!P. P IN Tm
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!j. j IN S
             ==> ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})) /\
        (!j P. j IN S /\ prime_ideal (ring_of_integers k) P /\
               ~(P = {ring_0 k}) /\ j SUBSET P
               ==> P IN Tm /\ ideal_valuation (ring_of_integers k) P j <= E)
        ==> sum S (\j. inv(&(ideal_norm (ring_of_integers k) j) rpow s)) <=
            product Tm (\P. sum(0..E) (\e.
              inv(&(ideal_norm (ring_of_integers k) P) rpow s) pow e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Tpr")
     (CONJUNCTS_THEN2 (LABEL_TAC "Sid") (LABEL_TAC "sup")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ABBREV_TAC
   `x = \P. inv(&(ideal_norm (ring_of_integers k) (P:A->bool)) rpow s)` THEN
  SUBGOAL_THEN
   `!P:A->bool. inv(&(ideal_norm (ring_of_integers k) P) rpow s) = x P`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_SUM_POW_EXPAND] THEN
  SUBGOAL_THEN
   `?ex. !(j:A->bool) (P:A->bool).
          ex j P =
          if P IN Tm then ideal_valuation (ring_of_integers k) P j else 0`
  (X_CHOOSE_TAC `ex:(A->bool)->(A->bool)->num`) THENL
   [EXISTS_TAC `\(j:A->bool) (P:A->bool).
          if P IN Tm then ideal_valuation (ring_of_integers k) P j else 0` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real e. (y pow e) rpow s = (y rpow s) pow e`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[real_pow; RPOW_ONE; RPOW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN S
        ==> (x:(A->bool)->real) j =
            product Tm (\P. x P pow (ex (j:A->bool) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
    USE_THEN "Sid" (STRIP_ASSUME_TAC o C MATCH_MP
                    (ASSUME `(j:A->bool) IN S`)) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
      IDEAL_NORM_FACTORIZATION) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
    SUBGOAL_THEN
     `nproduct {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                    (j:A->bool) SUBSET p}
        (\p. ideal_norm (ring_of_integers k) p EXP
             ideal_valuation (ring_of_integers k) p j) =
      nproduct Tm (\p. ideal_norm (ring_of_integers k) p EXP
                       ideal_valuation (ring_of_integers k) p j)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NPRODUCT_SUPERSET THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        USE_THEN "sup" (MP_TAC o SPECL [`j:A->bool`; `P:A->bool`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        USE_THEN "Tpr" (MP_TAC o C MATCH_MP (ASSUME `(P:A->bool) IN Tm`)) THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                       `j:A->bool`] IDEAL_VALUATION_EQ_0) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        UNDISCH_TAC `~(prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ (j:A->bool) SUBSET P)` THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[EXP]];
      ALL_TAC] THEN
    DISCH_TAC THEN EXPAND_TAC "x" THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ideal_norm (ring_of_integers k) (j:A->bool)`)) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; GSYM REAL_OF_NUM_POW; RPOW_PRODUCT] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_INV; GSYM REAL_POW_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (IMAGE (ex:(A->bool)->(A->bool)->num) S)
                  (\e. product Tm (\P. (x:(A->bool)->real) P pow e P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j1:A->bool`; `j2:A->bool`] THEN STRIP_TAC THEN
      USE_THEN "Sid" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(j1:A->bool) IN S`)) THEN
      USE_THEN "Sid" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(j2:A->bool) IN S`)) THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j1:A->bool`; `j2:A->bool`]
        DEDEKIND_IDEAL_EQ_VALUATION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(P:A->bool) IN Tm` THENL
       [FIRST_X_ASSUM(MP_TAC o C AP_THM `P:A->bool` o check (fun th ->
          concl th = `(ex:(A->bool)->(A->bool)->num) j1 = ex j2`)) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j1:A->bool`]
          IDEAL_VALUATION_EQ_0) THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j2:A->bool`]
          IDEAL_VALUATION_EQ_0) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        REMOVE_THEN "sup" (fun th ->
          MP_TAC(SPECL [`j1:A->bool`; `P:A->bool`] th) THEN
          MP_TAC(SPECL [`j2:A->bool`; `P:A->bool`] th)) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `x:(A->bool)->real` (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{e:(A->bool)->num | (!P. P IN Tm ==> e P IN 0..E) /\
                                    (!P. ~(P IN Tm) ==> e P = 0)}` THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Sid" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(j:A->bool) IN S`)) THEN
    USE_THEN "Tpr" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(P:A->bool) IN Tm`)) THEN
    ASM_CASES_TAC `(j:A->bool) SUBSET P` THENL
     [REMOVE_THEN "sup" (MP_TAC o SPECL [`j:A->bool`; `P:A->bool`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j:A->bool`]
        IDEAL_VALUATION_EQ_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[LE_0]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    EXPAND_TAC "x" THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]]);;

let NUMBER_FIELD_LOG_ZETA_LE_PRIME_SUM = prove
 (`!k:A ring s B.
        number_field k /\ &1 < s /\
        (!N. sum {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P <= N}
                 (\P. inv(&(ideal_norm (ring_of_integers k) P) rpow s)) <= B)
        ==> log(real_infsum (from 1)
                 (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m}) *
                      inv(&m rpow s))) <=
            B + &2 * real_infsum (from 1)
                      (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                       ~(j = {ring_0 k}) /\
                                       ideal_norm (ring_of_integers k) j = m}) *
                           inv(&m rpow &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ABBREV_TAC
   `a = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) =
                          m}):real` THEN
  SUBGOAL_THEN
   `!t. (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                         ~(j = {ring_0 k}) /\
                         ideal_norm (ring_of_integers k) (j:A->bool) = m}) *
             inv(&m rpow t)) = (\m. (a:num->real) m * inv(&m rpow t))`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!S t. FINITE S /\
          (!j. j IN S
               ==> ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})) /\
          &1 < t
          ==> real_summable (from 1) (\m. (a:num->real) m * inv(&m rpow t)) /\
              sum S (\j. inv(&(ideal_norm (ring_of_integers k) (j:A->bool))
                               rpow t)) <=
              real_infsum (from 1) (\m. a m * inv(&m rpow t))`
  (LABEL_TAC "zl") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "a" THEN
    MATCH_MP_TAC NUMBER_FIELD_IDEAL_SUM_LE_ZETA THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = \P. inv(&(ideal_norm (ring_of_integers k) (P:A->bool)) rpow s)` THEN
  SUBGOAL_THEN
   `!P:A->bool. &2 <= (&(ideal_norm (ring_of_integers k) P):real) /\
                FINITE(ring_carrier(quotient_ring (ring_of_integers k) P))
                ==> &0 <= x P /\ x P <= inv(&2) /\
                    x P pow 2 <=
                    inv(&(ideal_norm (ring_of_integers k) P) rpow &2)`
  (LABEL_TAC "xb") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    EXPAND_TAC "x" THEN
    SPEC_TAC(`&(ideal_norm (ring_of_integers k) (P:A->bool)):real`,
             `y:real`) THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `y:real` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`y:real`; `1`] RPOW_POW) THEN
      REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN(fun th ->
        GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2; GSYM REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&2 <= y:real ==> &0 < y`] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&2 <= y:real ==> &0 < y`] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. sum(1..N) (\m. (a:num->real) m * inv(&m rpow s)) <=
        exp(B + &2 * real_infsum (from 1) (\m. a m * inv(&m rpow &2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN
     `sum(1..N) (\m. (a:num->real) m * inv(&m rpow s)) =
      sum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (j:A->bool) <= N}
          (\j. inv(&(ideal_norm (ring_of_integers k) j) rpow s))`
    SUBST1_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `\m. inv(&m rpow s)`; `N:num`]
        NUMBER_FIELD_IDEAL_WEIGHTED_COUNT_SUM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= N}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) (P:A->bool) <= N}
        (\P. sum(0..N) (\e.
               inv(&(ideal_norm (ring_of_integers k) P) rpow s) pow e))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC NUMBER_FIELD_IDEAL_SUM_LE_EULER_PRODUCT THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM; IN_ELIM_THM] THEN
     MAP_EVERY X_GEN_TAC [`j:A->bool`; `P:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
         NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (j:A->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers k) (j:A->bool) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
      IDEAL_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`; `P:A->bool`]
      IDEAL_NORM_SUBSET_DIVIDES) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `v = ideal_valuation (ring_of_integers k) P (j:A->bool)` THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `v:num`]
    IDEAL_NORM_IDEAL_POW) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j:A->bool`;
                 `v:num`] DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`;
                 `ideal_pow (ring_of_integers k) P v:A->bool`]
    IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `v:num` LT_POW2_REFL) THEN
  MP_TAC(SPECL [`2`; `ideal_norm (ring_of_integers k) (P:A->bool)`; `v:num`]
    EXP_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     SUBGOAL_THEN
     `!P:A->bool. inv(&(ideal_norm (ring_of_integers k) P) rpow s) = x P`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) (P:A->bool) <= N}
              (\P. exp((x:(A->bool)->real) P + &2 * x P pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "xb" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; STRIP_TAC] THEN
      ASM_SIMP_TAC[REAL_SUM_GP_LE_EXP] THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[REAL_POW_LE];
      ALL_TAC] THEN
     ASM_SIMP_TAC[GSYM REAL_EXP_SUM; REAL_EXP_MONO_LE; SUM_ADD; SUM_LMUL] THEN
     MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
        is_forall(concl th) && free_in `B:real` (concl th))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ideal_norm (ring_of_integers k) (P:A->bool) <= N}
            (\P. inv(&(ideal_norm (ring_of_integers k) P) rpow &2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
          NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        USE_THEN "xb" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; SIMP_TAC[]];
        USE_THEN "zl" (MP_TAC o SPECL
         [`{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ideal_norm (ring_of_integers k) (P:A->bool) <= N}`;
          `&2:real`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL] THEN REAL_ARITH_TAC;
          SIMP_TAC[]]]]];
    ALL_TAC] THEN
  USE_THEN "zl" (MP_TAC o SPECL
   [`{ring_carrier(ring_of_integers k):A->bool}`; `s:real`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_SING; IN_SING] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A->bool` THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_IDEAL_CARRIER] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_SING] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SUM_SING; IDEAL_NORM_CARRIER; RPOW_ONE; REAL_INV_1] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\m. (a:num->real) m * inv(&m rpow s)`; `1`;
                 `exp(B + &2 * real_infsum (from 1)
                                (\m. (a:num->real) m * inv(&m rpow &2)))`]
    REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
    STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(exp(B + &2 * real_infsum (from 1)
                                (\m. (a:num->real) m * inv(&m rpow &2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[LOG_EXP; REAL_LE_REFL]]);;


(* ------------------------------------------------------------------------- *)
(* Primes of degree one.                                                     *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_DEGREE_ONE_WEIGHTED_SUM = prove
 (`!k:A ring s0 (f:num->real) M.
        number_field k
        ==> sum(0..M) (\p. if prime p /\ ~(p IN s0)
                           then &(CARD {q | prime_ideal
                                        (ring_of_integers k) q /\
                                            ring_of_num k p IN q /\
                                            ideal_norm (ring_of_integers k) q =
                                            p}) * f p
                           else &0) =
            sum {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                     prime(ideal_norm (ring_of_integers k) q) /\
                     ~(ideal_norm (ring_of_integers k) q IN s0) /\
                     ideal_norm (ring_of_integers k) q <= M}
                (\q. f(ideal_norm (ring_of_integers k) q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  ABBREV_TAC
   `AM = {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
              prime(ideal_norm (ring_of_integers k) q) /\
              ~(ideal_norm (ring_of_integers k) q IN s0) /\
              ideal_norm (ring_of_integers k) (q:A->bool) <= M}` THEN
  SUBGOAL_THEN `FINITE(AM:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (j:A->bool) <= M}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    EXPAND_TAC "AM" THEN SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\q. ideal_norm (ring_of_integers k) (q:A->bool)`;
                 `\q. (f:num->real)(ideal_norm (ring_of_integers k)
                                      (q:A->bool))`;
                 `AM:(A->bool)->bool`; `0..M`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
    EXPAND_TAC "AM" THEN SIMP_TAC[IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
    EXPAND_TAC "AM" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{q | q IN AM /\ ideal_norm (ring_of_integers k) (q:A->bool) = p} =
    {q | prime_ideal (ring_of_integers k) q /\ ring_of_num k p IN q /\
         ideal_norm (ring_of_integers k) q = p}`
  SUBST1_TAC THENL
   [EXPAND_TAC "AM" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:A->bool` THEN
    ASM_CASES_TAC `ideal_norm (ring_of_integers k) (q:A->bool) = p` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) (q:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `q:A->bool`]
        IDEAL_NORM_IN_IDEAL) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT;
                   RING_OF_INTEGERS];
      DISCH_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_of_num k p IN (q:A->bool)` THEN
      ASM_REWRITE_TAC[IN_SING] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_CHAR_EQ_0] o check
        (fun th -> concl th = `ring_char(k:A ring) = 0`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum {q | prime_ideal (ring_of_integers k) q /\ ring_of_num k p IN q /\
             ideal_norm (ring_of_integers k) (q:A->bool) = p}
        (\q. (f:num->real) p)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_CONST o rand o snd) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `AM:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "AM" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_TAC THEN UNDISCH_TAC `ring_of_num k p IN (q:A->bool)` THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_CHAR_EQ_0] o check
      (fun th -> concl th = `ring_char(k:A ring) = 0`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[PRIME_0];
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]);;

(* The primes of non-prime norm p^f (f >= 2) contribute at most 2 [K:Q]: at  *)
(* most [K:Q] primes lie over each p, and sum 1/p^2 <= 2.                    *)

(* The interface: near s = 1 the sum over the rational primes outside a      *)
(* finite set s0 of #{q | N q = p} p^-s is summable and within a constant    *)
(* of -log(s - 1).                                                           *)
let NUMBER_FIELD_DEGREE_ONE_RATIONAL_PRIMES_LOG = prove
 (`!k:A ring s0.
        number_field k /\ FINITE s0
        ==> ?d C. &0 < d /\
                  !s. &1 < s /\ s < &1 + d
                      ==> real_summable (from 0)
                           (\p. if prime p /\ ~(p IN s0)
                                then &(CARD {q | prime_ideal
                                                  (ring_of_integers k) q /\
                                                 ring_of_num k p IN q /\
                                                 ideal_norm
                                                  (ring_of_integers k) q =
                                                 p}) * inv(&p rpow s)
                                else &0) /\
                          abs(real_infsum (from 0)
                               (\p. if prime p /\ ~(p IN s0)
                                    then &(CARD {q | prime_ideal
                                                      (ring_of_integers k) q /\
                                                     ring_of_num k p IN q /\
                                                     ideal_norm
                                                      (ring_of_integers k) q =
                                                     p}) * inv(&p rpow s)
                                    else &0) +
                              log(s - &1)) <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_ZETA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `c:real`
    (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `Z2 = real_infsum (from 1)
          (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                           ~(j = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) (j:A->bool) = m}) *
               inv(&m rpow &2))` THEN
  SUBGOAL_THEN `&0 <= Z2:real` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`; `&2:real`]
      NUMBER_FIELD_IDEAL_SUM_LE_ZETA) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; SUM_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `K1 = sum s0 (\p. &(CARD {q | prime_ideal (ring_of_integers k) q /\
                                 ring_of_num k p IN q /\
                                 ideal_norm (ring_of_integers k) (q:A->bool) =
                                 p})) +
         &2 * &(extension_degree (subfield_generated k {},k)
                  (I:A->A))` THEN
  SUBGOAL_THEN `&0 <= K1:real` ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN MATCH_MP_TAC REAL_LE_ADD THEN
    SIMP_TAC[SUM_POS_LE; REAL_POS; REAL_LE_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `abs(log C) + abs(log c) + K1 + &3 * Z2`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th ->
    is_forall(concl th) && free_in `C:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Dt = \p. if prime p /\ ~(p IN s0)
             then &(CARD {q | prime_ideal (ring_of_integers k) q /\
                              ring_of_num k p IN q /\
                              ideal_norm (ring_of_integers k) (q:A->bool) =
                              p}) * inv(&p rpow s)
             else &0` THEN
  SUBGOAL_THEN
   `!M. sum(0..M) Dt =
        sum {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                 prime(ideal_norm (ring_of_integers k) q) /\
                 ~(ideal_norm (ring_of_integers k) q IN s0) /\
                 ideal_norm (ring_of_integers k) (q:A->bool) <= M}
            (\q. inv(&(ideal_norm (ring_of_integers k) q) rpow s))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Dt" THEN
    MP_TAC(ISPECL [`k:A ring`; `s0:num->bool`; `\p:num. inv(&p rpow s)`;
                   `M:num`] NUMBER_FIELD_DEGREE_ONE_WEIGHTED_SUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Zs = real_infsum (from 1)
          (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                           ~(j = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) (j:A->bool) = m}) *
               inv(&m rpow s))` THEN
  SUBGOAL_THEN `!M. sum(0..M) Dt <= log Zs + Z2` ASSUME_TAC THENL
   [X_GEN_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `{q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
            prime(ideal_norm (ring_of_integers k) q) /\
            ~(ideal_norm (ring_of_integers k) q IN s0) /\
            ideal_norm (ring_of_integers k) (q:A->bool) <= M}`;
      `s:real`] NUMBER_FIELD_PRIME_IDEAL_SUM_LE_LOG_ZETA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (j:A->bool) <= M}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Dt:num->real`; `0`; `log Zs + Z2`]
    REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    EXPAND_TAC "Dt" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:real`; `real_infsum (from 0) Dt + K1`]
    NUMBER_FIELD_LOG_ZETA_LE_PRIME_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN
     `FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= N}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ideal_norm (ring_of_integers k) (P:A->bool) <= N}`;
      `\P:A->bool. prime(ideal_norm (ring_of_integers k) P)`;
      `\P:A->bool. inv(&(ideal_norm (ring_of_integers k) P) rpow s)`;
      `\P:A->bool. inv(&(ideal_norm (ring_of_integers k) P) rpow s)`]
     SUM_CASES) THEN
    ASM_REWRITE_TAC[COND_ID; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "K1" THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= d + s0 /\ b <= t ==> a + b <= d + (s0 + t:real)`) THEN
    CONJ_TAC THENL
    [SUBGOAL_THEN
     `{x | (prime_ideal (ring_of_integers k) x /\ ~(x = {ring_0 k}) /\
            ideal_norm (ring_of_integers k) x <= N) /\
           prime (ideal_norm (ring_of_integers k) x)} =
      {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
           prime(ideal_norm (ring_of_integers k) q) /\
           ~(ideal_norm (ring_of_integers k) q IN {}) /\
           ideal_norm (ring_of_integers k) (q:A->bool) <= N}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:num->bool`; `\p:num. inv(&p rpow s)`;
                   `N:num`] NUMBER_FIELD_DEGREE_ONE_WEIGHTED_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..N) Dt +
      sum(0..N) (\p. if prime p /\ p IN s0
                     then &(CARD {q | prime_ideal (ring_of_integers k) q /\
                                      ring_of_num k p IN q /\
                                      ideal_norm (ring_of_integers k)
                                        (q:A->bool) = p}) *
                          inv(&p rpow s)
                     else &0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      EXPAND_TAC "Dt" THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
      ASM_CASES_TAC `prime p` THEN ASM_CASES_TAC `(p:num) IN s0` THEN
      ASM_REWRITE_TAC[REAL_ADD_LID; REAL_ADD_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Dt:num->real`; `from 0`; `N:num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      ASM_REWRITE_TAC[FROM_INTER_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      EXPAND_TAC "Dt" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..N) (\p. if p IN s0
                     then &(CARD {q | prime_ideal (ring_of_integers k) q /\
                                      ring_of_num k p IN q /\
                                      ideal_norm (ring_of_integers k)
                                        (q:A->bool) = p})
                     else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `(p:num) IN s0` THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC RPOW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[PRIME_GE_2; LE_TRANS; ARITH_RULE `1 <= 2`];
                      ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\p:num. (p:num) IN s0`; `0..N`;
                   `\p. &(CARD {q | prime_ideal (ring_of_integers k) q /\
                                    ring_of_num k p IN q /\
                                    ideal_norm (ring_of_integers k)
                                      (q:A->bool) = p}):real`]
      SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[REAL_POS] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM];
     SUBGOAL_THEN
     `{x | (prime_ideal (ring_of_integers k) x /\ ~(x = {ring_0 k}) /\
            ideal_norm (ring_of_integers k) x <= N) /\
           ~prime (ideal_norm (ring_of_integers k) x)} =
      {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
           ~prime(ideal_norm (ring_of_integers k) q) /\
           ideal_norm (ring_of_integers k) (q:A->bool) <= N}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC NUMBER_FIELD_NONPRIME_NORM_SUM_LE THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s - &1:real` ASSUME_TAC THENL
  [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c / (s - &1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Zs:real` ASSUME_TAC THENL
  [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C:real` ASSUME_TAC THENL
   [SUBGOAL_THEN `C = (C / (s - &1)) * (s - &1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `s - &1:real`] LOG_DIV) THEN
  MP_TAC(SPECL [`C:real`; `s - &1:real`] LOG_DIV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`c / (s - &1)`; `Zs:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`Zs:real`; `C / (s - &1)`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;
