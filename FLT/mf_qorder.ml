(* ========================================================================= *)
(* q-expansion coefficients below a real exponential decay rate vanish: if   *)
(* f has a q-expansion sum a n q^n at width h > 0 and, for Im z >= c,        *)
(* norm(f z) <= M * exp(-2 pi L Im z / h), then a n = 0 for every n < L.     *)
(*                                                                           *)
(* The theorem is QCOEFF_ZERO_EXP_BOUND (period 1; the Big-O at Im-infinity  *)
(* as ?M c. !z. c <= Im z ==> ...; no bounded_at_infinity hypothesis, which  *)
(* follows from the bound as L > n >= 0).                                    *)
(* Helper (the series form, any period h > 0, real exponent L):              *)
(*   QEXPANSION_ORDER_CONVERSE_EXP.                                          *)
(* ========================================================================= *)

needs "FLT/mf_structure.ml";;

(* ------------------------------------------------------------------------- *)
(* A function with a q-expansion sum a n q^n at width h > 0 and              *)
(* norm(f z) <= M * exp(-2 pi L Im z / h) for Im z >= c has a n = 0          *)
(* for every n < L.                                                          *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_ORDER_CONVERSE_EXP = prove
 (`!h f a L c M.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. c <= Im z ==> norm(f z) <= M * exp(--(&2 * pi * L * Im z / h)))
        ==> !n. &n < L ==> a n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->complex) i = Cx(&0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_TRANS THEN
    EXISTS_TAC `&n:real` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `n:num`]
    QEXPANSION_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z. (f:complex->complex) z / nome h z pow n`;
                 `\i. (a:num->complex)(i + n)`] QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN
  ABBREV_TAC `k = &2 * pi * (L - &n) / h` THEN
  SUBGOAL_THEN `&0 < k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_SUB_LT;
                 REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  EXISTS_TAC `max c ((abs M + &1) / (e * k))` THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; NORM_NOME;
              GSYM REAL_EXP_N] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `M * exp(--(&2 * pi * L * Im z / h))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(&2 * pi * L * Im z / h)) =
    exp(--(k * Im z)) * exp(&n * --(&2 * pi * Im z / h))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN EXPAND_TAC "k" THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_NEG] THEN
  SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `e * (&1 + k * Im z)` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(abs M + &1) / (e * k) <= Im z` THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_LE_X]]);;

(* ------------------------------------------------------------------------- *)
(* The width-1 q-coefficients of a holomorphic 1-periodic function on        *)
(* the upper half plane that is O(exp(-2 pi L Im z)) at Im-infinity vanish   *)
(* below L.                                                                  *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_ZERO_EXP_BOUND = prove
 (`!f L n.
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (?M c. !z. c <= Im z
                   ==> norm(f z) <= M * exp(--(&2 * pi * L) * Im z)) /\
        &n < L
        ==> qcoefficient (&1) f n = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `c:real`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_MUL_LNEG; GSYM REAL_MUL_ASSOC]) THEN
  SUBGOAL_THEN `&0 <= L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n:real` THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`] QEXPANSION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01; BOUNDED_AT_INFINITY_ALT] THEN
    MAP_EVERY EXISTS_TAC [`abs M`; `max c (&0)`] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `M * exp(--(&2 * pi * L * Im z))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs M * exp(--(&2 * pi * L * Im z))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE; REAL_EXP_POS_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; PI_POS_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`]
    QCOEFF_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`; `L:real`;
                 `c:real`; `M:real`] QEXPANSION_ORDER_CONVERSE_EXP) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
