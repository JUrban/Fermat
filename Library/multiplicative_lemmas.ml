(* ========================================================================= *)
(* Lemmas on divisor sums and on Moebius inversion with the divisor function *)
(* that the proofs of this repository use beside Library/multiplicative.ml.  *)
(* ========================================================================= *)

needs "Library/multiplicative.ml";;

let DIVIDES_12_DIVISOR_SUM_3_5 = prove
 (`!n. 12 divides 5 * divisor_sum 3 n + 7 * divisor_sum 5 n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVISOR_SUM_0; MULT_CLAUSES; ADD_CLAUSES; DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. 12 divides 5 * d EXP 3 + 7 * d EXP 5` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN
     `(5 * d EXP 3 + 7 * d EXP 5) MOD 12 =
      (5 * (d MOD 12) EXP 3 + 7 * (d MOD 12) EXP 5) MOD 12`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
      ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN REWRITE_TAC[MOD_EXP_MOD];
      ALL_TAC] THEN
    SUBGOAL_THEN `d MOD 12 < 12` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`d MOD 12`,`r:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[divisor_sum; GSYM NSUM_LMUL] THEN
  ASM_SIMP_TAC[GSYM NSUM_ADD; FINITE_DIVISORS] THEN
  MATCH_MP_TAC DIVIDES_NSUM THEN ASM_SIMP_TAC[FINITE_DIVISORS]);;

let TAU_MOBIUS_INVERSION = prove
 (`!f g:num->real.
        (!n. 1 <= n
             ==> g n = sum {l | l divides n} (\l. &(tau(n DIV l)) * f l))
        ==> !n. 1 <= n
                ==> f n = sum {d | d divides n}
                              (\d. mobius d *
                                   sum {e | e divides n DIV d}
                                       (\e. mobius e * g((n DIV d) DIV e)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "g") THEN
  SUBGOAL_THEN
   `!n d. 1 <= n /\ d divides n
          ==> ~(n = 0) /\ ~(d = 0) /\ ~(n DIV d = 0) /\ 1 <= n DIV d /\
              FINITE {e | e divides n}`
  (LABEL_TAC "div") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(n DIV d = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `d:num`] DIVIDES_DIV_SELF) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> (g:num->real) n =
            sum {m | m divides n} (\m. sum {l | l divides m} f)`
  (LABEL_TAC "h") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "g" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `1 <= n`)]) THEN
    USE_THEN "div" (STRIP_ASSUME_TAC o C MATCH_MP
     (CONJ (ASSUME `1 <= n`) (SPEC `n:num` DIVIDES_REFL))) THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `sum {m | m divides n}
          (\m. sum {l | l IN {l | l divides n} /\ l divides m}
                   (\l. (f:num->real) l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `l:num` THEN
      EQ_TAC THEN SIMP_TAC[] THEN
      UNDISCH_TAC `(m:num) divides n` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_RESTRICT o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "div" (STRIP_ASSUME_TAC o C MATCH_MP
     (CONJ (ASSUME `1 <= n`) (ASSUME `(l:num) divides n`))) THEN
    SUBGOAL_THEN
     `{m | m divides n /\ l divides m} =
      IMAGE (\e. l * e) {e | e divides n DIV l}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        REWRITE_TAC[divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
        X_GEN_TAC `e:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
        REWRITE_TAC[GSYM divides] THEN
        MATCH_MP_TAC DIVIDES_DIVIDES_DIV_IMP THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `e:num`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(SPECL [`n:num`; `l:num`; `e:num`] DIVIDES_DIVIDES_DIV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {e | e divides n DIV l} /\
      CARD(IMAGE (\e. l * e) {e | e divides n DIV l}) = tau(n DIV l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS; tau] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; EQ_MULT_LCANCEL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`\m. sum {l | l divides m} (f:num->real)`; `g:num->real`]
    MOBIUS_INVERSION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "inv1" o REWRITE_RULE[])] THEN
  MP_TAC(SPECL [`f:num->real`; `\m. sum {l | l divides m} (f:num->real)`]
    MOBIUS_INVERSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv2") THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "inv2" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `1 <= n`)]) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "div" (STRIP_ASSUME_TAC o C MATCH_MP
   (CONJ (ASSUME `1 <= n`) (ASSUME `(d:num) divides n`))) THEN
  USE_THEN "inv1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
